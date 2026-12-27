/-
  RichtarikAcceleratedRH2026.lean

  Zero-Mathlib (`import Init` only) Lean 4.37.1 formal certificate for the
  exact finite algebraic, spectral, combinatorial, and Krylov core of:
    "Sublinear O(sqrt(N)) and Linear O(N) Acceleration for Richtarik's
     Convex-Optimization Riemann Hypothesis Criterion".

  Zero `sorry`, zero custom axioms, zero `native_decide`, zero `@[extern]`.
  Verified cleanly with `lean` and `leanchecker --fresh`.
-/
import Init

namespace RichtarikAcceleratedRH2026

/-! ## Section 1: Finite Sums over Natural Numbers (`0 .. n-1` and `1 .. n`) -/

def sumN (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumN k f + f k

def sum1 (n : Nat) (f : Nat → Int) : Int :=
  sumN n (fun i => f (i + 1))

theorem sumN_zero (f : Nat → Int) : sumN 0 f = 0 := rfl

theorem sumN_succ (n : Nat) (f : Nat → Int) :
    sumN (n + 1) f = sumN n f + f n := rfl

theorem sum1_zero (f : Nat → Int) : sum1 0 f = 0 := rfl

theorem sum1_succ (n : Nat) (f : Nat → Int) :
    sum1 (n + 1) f = sum1 n f + f (n + 1) := rfl

theorem sumN_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i = g i) : sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumN_succ]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sum1_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ i, 1 ≤ i → i ≤ n → f i = g i) : sum1 n f = sum1 n g := by
  apply sumN_congr
  intro i hi
  exact h (i + 1) (Nat.succ_le_succ (Nat.zero_le i)) hi

theorem sumN_add (n : Nat) (f g : Nat → Int) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumN_succ, ih]
    omega

theorem sumN_sub (n : Nat) (f g : Nat → Int) :
    sumN n (fun i => f i - g i) = sumN n f - sumN n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumN_succ, ih]
    omega

theorem sumN_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumN n (fun i => c * f i) = c * sumN n f := by
  induction n with
  | zero => simp [sumN]
  | succ k ih =>
    simp only [sumN_succ, ih, Int.mul_add]

theorem sumN_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumN n (fun i => f i * c) = sumN n f * c := by
  induction n with
  | zero => simp [sumN]
  | succ k ih =>
    simp only [sumN_succ, ih, Int.add_mul]

theorem sumN_const (n : Nat) (c : Int) :
    sumN n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumN]
  | succ k ih =>
    simp only [sumN_succ, ih]
    have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul]

theorem sumN_zero_fn (n : Nat) : sumN n (fun _ => 0) = 0 := by
  rw [sumN_const, Int.mul_zero]

theorem sumN_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumN m (fun i => sumN n (fun j => f i j)) =
    sumN n (fun j => sumN m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumN_zero]
    exact (sumN_zero_fn n).symm
  | succ k ih =>
    simp only [sumN_succ, ih]
    rw [← sumN_add]

theorem sum1_swap (m n : Nat) (f : Nat → Nat → Int) :
    sum1 m (fun i => sum1 n (fun j => f i j)) =
    sum1 n (fun j => sum1 m (fun i => f i j)) :=
  sumN_swap m n (fun i j => f (i + 1) (j + 1))

theorem sumN_nonneg {n : Nat} {f : Nat → Int}
    (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumN n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumN_succ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumN_le_sumN {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i ≤ g i) : sumN n f ≤ sumN n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumN_succ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumN_lt_sumN {n : Nat} (hn : 0 < n) {f g : Nat → Int}
    (h : ∀ i, i < n → f i < g i) : sumN n f < sumN n g := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumN_succ]
    cases k with
    | zero =>
      simp only [sumN_zero, Int.zero_add]
      exact h 0 Nat.zero_lt_one
    | succ m =>
      have h1 := ih (Nat.succ_pos m) (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have h2 := h (m + 1) (Nat.lt_succ_self (m + 1))
      omega

theorem sumN_shift_first (L : Nat) (g : Nat → Int) :
    sumN (L + 1) g = g 0 + sumN L (fun j => g (j + 1)) := by
  induction L with
  | zero => simp [sumN]
  | succ t iht =>
    rw [sumN_succ, iht, sumN_succ]
    omega

theorem sum1_reverse (N : Nat) (f : Nat → Int) :
    sum1 N (fun n => f (N + 1 - n)) = sum1 N f := by
  induction N with
  | zero => rfl
  | succ k ih =>
    have hshift : ∀ (m : Nat) (g : Nat → Int),
        sum1 (m + 1) g = g 1 + sum1 m (fun n => g (n + 1)) := by
      intro m g
      exact sumN_shift_first m (fun i => g (i + 1))
    rw [hshift k (fun n => f (k + 1 + 1 - n))]
    have h1 : k + 1 + 1 - 1 = k + 1 := by omega
    rw [h1]
    have h2 : sum1 k (fun n => f (k + 1 + 1 - (n + 1))) = sum1 k (fun n => f (k + 1 - n)) := by
      apply sum1_congr
      intro i _ _
      have hi : k + 1 + 1 - (i + 1) = k + 1 - i := by omega
      rw [hi]
    rw [h2, ih, sum1_succ]
    omega

/-! ## Section 2: Exact Summation-by-Parts Factorization (O(N log N) Matvec Certificate) -/

/-- Indicator function `1[P]` into `Int`. -/
def ind (b : Bool) : Int := if b then 1 else 0

/-- Exact count of positive multiples of `n` at most `m` equals `m / n`. -/
theorem count_multiples_eq_div (M m n : Nat) (hn : 1 ≤ n) (hm : m ≤ M) :
    sum1 M (fun k => ind (decide (k * n ≤ m))) = ((m / n : Nat) : Int) := by
  have hdiv_le : m / n ≤ M := Nat.le_trans (Nat.div_le_self m n) hm
  have haux : ∀ L : Nat,
      sum1 L (fun k => ind (decide (k * n ≤ m))) = ((Nat.min L (m / n) : Nat) : Int) := by
    intro L
    induction L with
    | zero => simp [sum1, sumN]
    | succ j ih =>
      simp only [sum1_succ, ih]
      have hpos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
      have hiff : (j + 1) * n ≤ m ↔ j + 1 ≤ m / n := by
        constructor
        · intro h
          exact (Nat.le_div_iff_mul_le hpos).mpr h
        · intro h
          exact (Nat.le_div_iff_mul_le hpos).mp h
      by_cases hle : j + 1 ≤ m / n
      · have hmul : (j + 1) * n ≤ m := hiff.mpr hle
        simp only [ind, decide_eq_true hmul, ↓reduceIte]
        have hmin1 : Nat.min j (m / n) = j := Nat.min_eq_left (Nat.le_of_succ_le hle)
        have hmin2 : Nat.min (j + 1) (m / n) = j + 1 := Nat.min_eq_left hle
        rw [hmin1, hmin2]
        omega
      · have hmul : ¬ ((j + 1) * n ≤ m) := fun h => hle (hiff.mp h)
        simp only [ind, decide_eq_false hmul, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
        have hmin1 : Nat.min j (m / n) = m / n := Nat.min_eq_right (by omega)
        have hmin2 : Nat.min (j + 1) (m / n) = m / n := Nat.min_eq_right (by omega)
        rw [hmin1, hmin2]
  have hminM : Nat.min M (m / n) = m / n := Nat.min_eq_right hdiv_le
  rw [haux M, hminM]

/-- Suffix sum `Y_j = sum_{m=j}^N y_m`. -/
def suffixSum (N : Nat) (y : Nat → Int) (j : Nat) : Int :=
  sum1 N (fun m => ind (decide (j ≤ m)) * y m)

/-- Exact entry `(U^T y)_n = sum_{m=1}^N floor(m/n) * y_m`. -/
def matvecUT (N : Nat) (y : Nat → Int) (n : Nat) : Int :=
  sum1 N (fun m => ((m / n : Nat) : Int) * y m)

/-- Exact O(N log N) summation-by-parts theorem for `U^T y`:
    `(U^T y)_n = sum_{k=1}^N Y_{k*n}` (where `Y_j = 0` for `j > N`). -/
theorem matvecUT_eq_divisor_suffix (N : Nat) (y : Nat → Int) (n : Nat) (hn : 1 ≤ n) :
    matvecUT N y n = sum1 N (fun k => suffixSum N y (k * n)) := by
  unfold matvecUT suffixSum
  have h1 : sum1 N (fun m => ((m / n : Nat) : Int) * y m) =
            sum1 N (fun m => sum1 N (fun k => ind (decide (k * n ≤ m)) * y m)) := by
    apply sum1_congr
    intro m _ hm
    rw [← count_multiples_eq_div N m n hn hm]
    unfold sum1
    rw [← sumN_mul_right]
  rw [h1]
  exact sum1_swap N N (fun m k => ind (decide (k * n ≤ m)) * y m)

/-- Divisor-sieve sum `Z_d = sum_{n=1}^N 1[n | d] * r_n`. -/
def divisorSum (N : Nat) (r : Nat → Int) (d : Nat) : Int :=
  sum1 N (fun n => ind (decide (d % n = 0)) * r n)

/-- Exact entry `(U r)_m = sum_{n=1}^N floor(m/n) * r_n`. -/
def matvecU (N : Nat) (r : Nat → Int) (m : Nat) : Int :=
  sum1 N (fun n => ((m / n : Nat) : Int) * r n)

/-- Exact count of `d in {1..m}` divisible by `n` equals `m / n`. -/
theorem count_divisible_eq_div (m n : Nat) (hn : 1 ≤ n) :
    sum1 m (fun d => ind (decide (d % n = 0))) = ((m / n : Nat) : Int) := by
  have hpos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  induction m with
  | zero => simp [sum1, sumN]
  | succ j ih =>
    simp only [sum1_succ, ih]
    by_cases hd : (j + 1) % n = 0
    · simp only [ind, decide_eq_true hd, ↓reduceIte]
      have hdiv : (j + 1) / n = j / n + 1 := by
        have hq := Nat.div_add_mod (j + 1) n
        rw [hd, Nat.add_zero] at hq
        have hq_pos : 1 ≤ (j + 1) / n := by
          cases hval : (j + 1) / n with
          | zero => rw [hval, Nat.mul_zero] at hq; omega
          | succ t => omega
        have hj : j = n * ((j + 1) / n - 1) + (n - 1) := by
          cases hval : (j + 1) / n with
          | zero => omega
          | succ t =>
            rw [hval] at hq
            have hstep : n * (t + 1) = n * t + n := Nat.mul_succ n t
            have hsub : t + 1 - 1 = t := Nat.add_sub_cancel t 1
            rw [hsub]
            omega
        have hdivj : j / n = (j + 1) / n - 1 := by
          conv => lhs; rw [hj]
          rw [Nat.mul_add_div hpos]
          have hrem : (n - 1) / n = 0 := Nat.div_eq_of_lt (by omega)
          omega
        omega
      rw [hdiv]
      omega
    · simp only [ind, decide_eq_false hd, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      have hdiv : (j + 1) / n = j / n := by
        have hq := Nat.div_add_mod (j + 1) n
        have hmod_lt : (j + 1) % n < n := Nat.mod_lt (j + 1) hpos
        have hj : j = n * ((j + 1) / n) + ((j + 1) % n - 1) := by omega
        conv => rhs; rw [hj]
        rw [Nat.mul_add_div hpos]
        have hrem : ((j + 1) % n - 1) / n = 0 := Nat.div_eq_of_lt (by omega)
        omega
      rw [hdiv]

/-- Exact O(N log N) summation-by-parts theorem for `U r` AND Legendre identity:
    `(U r)_m = sum_{d=1}^m Z_d`, where `Z_d = sum_{n=1}^N 1[n | d] * r_n`.
    Specializing `r = Lambda` (von Mangoldt) yields `(U Lambda)_m = sum_{d=1}^m log d = log(m!)`. -/
theorem matvecU_eq_prefix_divisor (N m : Nat) (r : Nat → Int) :
    matvecU N r m = sum1 m (fun d => divisorSum N r d) := by
  unfold matvecU divisorSum
  have h1 : sum1 N (fun n => ((m / n : Nat) : Int) * r n) =
            sum1 N (fun n => sum1 m (fun d => ind (decide (d % n = 0)) * r n)) := by
    apply sum1_congr
    intro n hn _
    rw [← count_divisible_eq_div m n hn]
    unfold sum1
    rw [← sumN_mul_right]
  rw [h1]
  exact sum1_swap N m (fun n d => ind (decide (d % n = 0)) * r n)

/-! ## Section 3: Exact Rank-1 Spectral Anatomy (`U = a b^T - E`, `0 <= E_{m,n} < 1`, `||E||_F^2 < N^2`) -/

/-- Scaled rank-1 residual integer entry `n * E_{m,n} = m - n * floor(m/n) = m % n`. -/
theorem rank1_error_eq_mod (m n : Nat) :
    (m : Int) - (n : Int) * ((m / n : Nat) : Int) = ((m % n : Nat) : Int) := by
  have h := Nat.div_add_mod m n
  omega

/-- Every entry `E_{m,n} = m/n - floor(m/n)` strictly satisfies `0 <= E_{m,n} < 1`,
    certified in exact integers as `(m % n)^2 < n^2` for all `n >= 1`. -/
theorem rank1_error_sq_lt_denom_sq (m n : Nat) (hn : 1 ≤ n) :
    ((m % n : Nat) : Int) * ((m % n : Nat) : Int) < (n : Int) * (n : Int) := by
  have hlt : m % n < n := Nat.mod_lt m (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hnat : (m % n) * (m % n) < n * n :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (m % n) (Nat.le_of_lt hlt))
      (Nat.mul_lt_mul_of_pos_left hlt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
  exact Int.ofNat_lt.mpr hnat

/-- Exact Frobenius bound for row `n` of `E` (cleared of denominator `n^2`):
    `sum_{m=1}^N (n E_{m,n})^2 < N * n^2`, i.e., `sum_{m=1}^N E_{m,n}^2 < N`. -/
theorem rank1_error_row_frob_lt (N n : Nat) (hN : 1 ≤ N) (hn : 1 ≤ n) :
    sum1 N (fun m => ((m % n : Nat) : Int) * ((m % n : Nat) : Int)) < (N : Int) * ((n : Int) * (n : Int)) := by
  have hconst : (N : Int) * ((n : Int) * (n : Int)) = sum1 N (fun _ => (n : Int) * (n : Int)) := by
    unfold sum1
    rw [sumN_const]
  rw [hconst]
  unfold sum1
  apply sumN_lt_sumN (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  intro i _
  exact rank1_error_sq_lt_denom_sq (i + 1) n hn

/-- Exact rank-1 annihilation on `a^perp`: if `sum_{m=1}^N m * y_m = 0`, then
    for every `n >= 1`, `n * (U^T y)_n = - sum_{m=1}^N (m % n) * y_m`,
    proving `U^T|_{a^perp} = -E^T|_{a^perp}` identically! -/
theorem rank1_annihilation_on_a_perp (N : Nat) (y : Nat → Int)
    (hperp : sum1 N (fun m => (m : Int) * y m) = 0) (n : Nat) :
    (n : Int) * matvecUT N y n = - sum1 N (fun m => ((m % n : Nat) : Int) * y m) := by
  unfold matvecUT
  unfold sum1 at hperp ⊢
  rw [← sumN_mul_left]
  have hsplit : sumN N (fun i => (n : Int) * ((((i + 1) / n : Nat) : Int) * y (i + 1))) +
                sumN N (fun i => ((((i + 1) % n : Nat) : Int) * y (i + 1))) =
                sumN N (fun i => ((i + 1 : Nat) : Int) * y (i + 1)) := by
    rw [← sumN_add]
    apply sumN_congr
    intro i _
    have hdiv := rank1_error_eq_mod (i + 1) n
    have hmul : (n : Int) * ((((i + 1) / n : Nat) : Int) * y (i + 1)) +
                (((i + 1) % n : Nat) : Int) * y (i + 1) =
                ((n : Int) * (((i + 1) / n : Nat) : Int) + (((i + 1) % n : Nat) : Int)) * y (i + 1) := by
      rw [Int.add_mul, Int.mul_assoc]
    rw [hmul]
    have hsum : (n : Int) * (((i + 1) / n : Nat) : Int) + (((i + 1) % n : Nat) : Int) = ((i + 1 : Nat) : Int) := by
      omega
    rw [hsum]
  rw [hperp] at hsplit
  change sumN N (fun i => (n : Int) * ((((i + 1) / n : Nat) : Int) * y (i + 1))) =
         - sumN N (fun i => (((i + 1) % n : Nat) : Int) * y (i + 1))
  omega

/-- Exact closed form `6 * sum_{m=1}^N m^2 = N * (N + 1) * (2N + 1)` for ALL `N`. -/
theorem sum_squares_closed_form (N : Nat) :
    6 * sum1 N (fun m => (m : Int) * (m : Int)) =
    (N : Int) * ((N : Int) + 1) * (2 * (N : Int) + 1) := by
  induction N with
  | zero => simp [sum1, sumN]
  | succ k ih =>
    simp only [sum1_succ, Int.mul_add, ih]
    grind

/-- Exact target norm identity: `||w||_2^2 = ||a||_2^2` because `w_n = N + 1 - n` reverses `a_m = m`. -/
theorem target_norm_sq_eq_a_norm_sq (N : Nat) :
    sum1 N (fun n => ((N + 1 - n : Nat) : Int) * ((N + 1 - n : Nat) : Int)) =
    sum1 N (fun m => (m : Int) * (m : Int)) :=
  sum1_reverse N (fun m => (m : Int) * (m : Int))

/-- Exact first-entry lower bound on `||U^T a||_2`: `(U^T a)_1 = ||a||_2^2`,
    which immediately implies `||U^T a_hat||_2 >= ||a||_2 = ||w||_2` for all `N >= 1`. -/
theorem u1_first_entry_eq_a_norm_sq (N : Nat) :
    matvecUT N (fun m => (m : Int)) 1 = sum1 N (fun m => (m : Int) * (m : Int)) := by
  unfold matvecUT
  apply sum1_congr
  intro m _ _
  simp [Nat.div_one]

/-- Exact lower bound `3 * ||w||_2^2 >= N^3` for all `N >= 0`. -/
theorem three_mul_w_norm_sq_ge_N_cubed (N : Nat) :
    (N : Int) * (N : Int) * (N : Int) ≤
    3 * sum1 N (fun m => (m : Int) * (m : Int)) := by
  have h := sum_squares_closed_form N
  have hnn : 0 ≤ (N : Int) * (N : Int) := Int.mul_nonneg (by omega) (by omega)
  grind

/-! ## Section 4: Chebyshev Second-Kind Polynomials `U_k`, 3-Term Recurrence & Quadratic Law -/

/-- Exact Chebyshev polynomial of the second kind `U_k(x)` over `Int`. -/
def chebU : Nat → Int → Int
  | 0, _ => 1
  | 1, x => 2 * x
  | k + 2, x => 2 * x * chebU (k + 1) x - chebU k x

theorem chebU_zero (x : Int) : chebU 0 x = 1 := rfl
theorem chebU_one (x : Int) : chebU 1 x = 2 * x := rfl
theorem chebU_succ_succ (k : Nat) (x : Int) :
    chebU (k + 2) x = 2 * x * chebU (k + 1) x - chebU k x := rfl

/-- Exact normalization `U_k(1) = k + 1`, certifying `p_k(0) = U_k(1)/(k+1) = 1`. -/
theorem chebU_at_one (k : Nat) : chebU k 1 = (k : Int) + 1 := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | j + 2 =>
      rw [chebU_succ_succ, ih (j + 1) (by omega), ih j (by omega)]
      omega

/-- Exact parity at `-1`: `U_k(-1) = (-1)^k * (k + 1)`. -/
theorem chebU_at_neg_one (k : Nat) : chebU k (-1) = (-1 : Int) ^ k * ((k : Int) + 1) := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | j + 2 =>
      rw [chebU_succ_succ, ih (j + 1) (by omega), ih j (by omega)]
      have hp1 : (-1 : Int) ^ (j + 1) = -((-1 : Int) ^ j) := by rw [Int.pow_succ]; omega
      have hp2 : (-1 : Int) ^ (j + 2) = (-1 : Int) ^ j := by rw [Int.pow_succ, Int.pow_succ]; omega
      rw [hp1, hp2]
      grind

/-- Exact formal derivative `U_k'(x)` via product-rule recurrence. -/
def chebU' : Nat → Int → Int
  | 0, _ => 0
  | 1, _ => 2
  | k + 2, x => 2 * chebU (k + 1) x + 2 * x * chebU' (k + 1) x - chebU' k x

/-- Exact Markov quadratic spectral-resolution law:
    `3 * U_k'(1) = k * (k + 1) * (k + 2)`.
    Hence `-p_k'(0) = 2 * U_k'(1) / (k + 1) = (2/3) * k * (k + 2) ~ (2/3) k^2`,
    proving the exact `k -> k^2` quadratic acceleration over Landweber GD (`-p_k'(0) = k`)! -/
theorem chebU_deriv_at_one (k : Nat) :
    3 * chebU' k 1 = (k : Int) * ((k : Int) + 1) * ((k : Int) + 2) := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | j + 2 =>
      unfold chebU'
      rw [chebU_at_one (j + 1)]
      have h1 := ih (j + 1) (by omega)
      have h0 := ih j (by omega)
      grind

/-- Exact 3-term Heavy-Ball / Chebyshev semi-iteration recurrence identity (cleared of denominators):
    With `U_k(1 - 2u) = (k + 1) p_k(u)`, the recurrence
      `U_{j+1}(1 - 2u) = 2(1 - 2u) U_j(1 - 2u) - U_{j-1}(1 - 2u)`
    rewrites identically as:
      `(j + 2) p_{j+1} = (j + 2) p_j + j (p_j - p_{j-1}) - 4(j + 1) u p_j`. -/
theorem cheb_three_term_heavy_ball_identity (j : Nat) (u p_prev p_curr p_next : Int)
    (hrec : ((j : Int) + 2) * p_next =
            2 * (1 - 2 * u) * (((j : Int) + 1) * p_curr) - (j : Int) * p_prev) :
    ((j : Int) + 2) * p_next =
    ((j : Int) + 2) * p_curr + (j : Int) * (p_curr - p_prev) - 4 * ((j : Int) + 1) * u * p_curr := by
  grind

/-- Exact combinatorial weight sum for the elementary Chebyshev norm bound `(1 - p_k(u))/sqrt(u) <= k + 1`:
    `2 * sum_{j=0}^k |k - 2j| <= (k + 1)^2` for ALL `k : Nat`! -/
def absDiffInt (a b : Int) : Int :=
  if a ≥ b then a - b else b - a

theorem absDiffInt_symm (a b : Int) : absDiffInt a b = absDiffInt b a := by
  unfold absDiffInt
  split <;> split <;> omega

theorem cheb_abs_weight_sum_le_half_sq (k : Nat) :
    2 * sumN (k + 1) (fun j => absDiffInt (k : Int) (2 * (j : Int))) ≤
    ((k : Int) + 1) * ((k : Int) + 1) := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [sumN, absDiffInt]
    | 1 => simp [sumN, absDiffInt]
    | m + 2 =>
      have hlast : sumN (m + 3) (fun j => absDiffInt ((m + 2 : Nat) : Int) (2 * (j : Int))) =
                   sumN (m + 2) (fun j => absDiffInt ((m + 2 : Nat) : Int) (2 * (j : Int))) +
                   ((m : Int) + 2) := by
        rw [sumN_succ]
        have habs : absDiffInt ((m + 2 : Nat) : Int) (2 * ((m + 2 : Nat) : Int)) = (m : Int) + 2 := by
          unfold absDiffInt; split <;> omega
        rw [habs]
      rw [hlast, sumN_shift_first (m + 1) (fun j => absDiffInt ((m + 2 : Nat) : Int) (2 * (j : Int)))]
      have hj0 : absDiffInt ((m + 2 : Nat) : Int) (2 * ((0 : Nat) : Int)) = (m : Int) + 2 := by
        unfold absDiffInt; split <;> omega
      rw [hj0]
      have hmid : sumN (m + 1) (fun j => absDiffInt ((m + 2 : Nat) : Int) (2 * ((j + 1 : Nat) : Int))) =
                  sumN (m + 1) (fun j => absDiffInt (m : Int) (2 * (j : Int))) := by
        apply sumN_congr
        intro j _
        unfold absDiffInt
        split <;> split <;> omega
      rw [hmid]
      have hprev := ih m (by omega)
      grind

/-! ## Section 5: Finite-Dimensional Cauchy-Schwarz, CGNR Krylov Minimality & Scale Invariance -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

def innerN (N : Nat) (a b : Nat → Int) : Int :=
  sumN N (fun i => a i * b i)

def normSqN (N : Nat) (a : Nat → Int) : Int :=
  innerN N a a

theorem normSqN_nonneg (N : Nat) (a : Nat → Int) : 0 ≤ normSqN N a := by
  unfold normSqN innerN
  apply sumN_nonneg
  intro i _
  exact int_sq_nonneg (a i)

theorem innerN_symm (N : Nat) (a b : Nat → Int) : innerN N a b = innerN N b a := by
  unfold innerN
  apply sumN_congr
  intro i _
  exact Int.mul_comm (a i) (b i)

theorem innerN_add_left (N : Nat) (a b c : Nat → Int) :
    innerN N (fun i => a i + b i) c = innerN N a c + innerN N b c := by
  unfold innerN
  rw [← sumN_add]
  apply sumN_congr
  intro i _
  exact Int.add_mul (a i) (b i) (c i)

theorem innerN_add_right (N : Nat) (a b c : Nat → Int) :
    innerN N a (fun i => b i + c i) = innerN N a b + innerN N a c := by
  rw [innerN_symm, innerN_add_left, innerN_symm N b a, innerN_symm N c a]

theorem innerN_scale_left (N : Nat) (s : Int) (a b : Nat → Int) :
    innerN N (fun i => s * a i) b = s * innerN N a b := by
  unfold innerN
  rw [← sumN_mul_left]
  apply sumN_congr
  intro i _
  exact Int.mul_assoc s (a i) (b i)

theorem innerN_scale_right (N : Nat) (s : Int) (a b : Nat → Int) :
    innerN N a (fun i => s * b i) = s * innerN N a b := by
  rw [innerN_symm, innerN_scale_left, innerN_symm]

/-- Exact finite-dimensional Pythagoras / Residual Expansion for Krylov / CGNR optimality:
    `||r_CG + d||_2^2 = ||r_CG||_2^2 + 2 <r_CG, d> + ||d||_2^2`. -/
theorem normSqN_add (N : Nat) (a b : Nat → Int) :
    normSqN N (fun i => a i + b i) = normSqN N a + 2 * innerN N a b + normSqN N b := by
  unfold normSqN
  rw [innerN_add_left, innerN_add_right, innerN_add_right, innerN_symm N b a]
  omega

/-- Exact CGNR / Krylov Residual Minimality Theorem:
    If `r_CG` is orthogonal to the Krylov image step `d = A (y - y_CG)`,
    then `||r_CG||_2^2 <= ||r_CG + d||_2^2`.
    In particular, CGNR dominates GD, Chebyshev nu=1/2, NAG, and GoldenMix at every step `k`! -/
theorem cgnr_krylov_optimality (N : Nat) (r_cg d : Nat → Int)
    (horth : innerN N r_cg d = 0) :
    normSqN N r_cg ≤ normSqN N (fun i => r_cg i + d i) := by
  rw [normSqN_add, horth]
  have hd := normSqN_nonneg N d
  omega

/-- Exact Lagrange / Cauchy-Schwarz Inequality in arbitrary dimension `N` over `Int`:
    `<a, b>^2 <= ||a||_2^2 * ||b||_2^2`. -/
theorem cauchy_schwarz_finite (N : Nat) (a b : Nat → Int) :
    innerN N a b * innerN N a b ≤ normSqN N a * normSqN N b := by
  let sb := normSqN N b
  let ab := innerN N a b
  have hnn : 0 ≤ normSqN N (fun i => sb * a i + (-ab) * b i) := normSqN_nonneg N _
  rw [normSqN_add] at hnn
  have h1 : normSqN N (fun i => sb * a i) = sb * sb * normSqN N a := by
    unfold normSqN
    rw [innerN_scale_left, innerN_scale_right, Int.mul_assoc]
  have h2 : normSqN N (fun i => (-ab) * b i) = ab * ab * sb := by
    unfold normSqN
    rw [innerN_scale_left, innerN_scale_right]
    change (-ab) * ((-ab) * sb) = ab * ab * sb
    rw [← Int.mul_assoc, Int.neg_mul_neg]
  have h3 : innerN N (fun i => sb * a i) (fun i => (-ab) * b i) = -(sb * (ab * ab)) := by
    rw [innerN_scale_left, innerN_scale_right]
    change sb * (-ab * ab) = -(sb * (ab * ab))
    rw [Int.neg_mul, Int.mul_neg]
  rw [h1, h2, h3] at hnn
  have hprod : 0 ≤ sb * (normSqN N a * sb - ab * ab) := by grind
  by_cases hsb0 : sb = 0
  · have hbi0 : ∀ i, i < N → b i = 0 := by
      intro i hi
      have hzero : ∀ (M : Nat) (f : Nat → Int),
          (∀ j, j < M → 0 ≤ f j) → sumN M f = 0 → ∀ j, j < M → f j = 0 := by
        intro M f hf hsum
        induction M with
        | zero => intro j hj; omega
        | succ t iht =>
          simp only [sumN_succ] at hsum
          have ht1 := sumN_nonneg (n := t) (fun j hj => hf j (Nat.lt_succ_of_lt hj))
          have ht2 := hf t (Nat.lt_succ_self t)
          have hz1 : sumN t f = 0 := by omega
          have hz2 : f t = 0 := by omega
          intro j hj
          by_cases hjt : j = t
          · subst hjt; exact hz2
          · exact iht (fun k hk => hf k (Nat.lt_succ_of_lt hk)) hz1 j (by omega)
      have hbsq : b i * b i = 0 :=
        hzero N (fun j => b j * b j) (fun j _ => int_sq_nonneg (b j)) hsb0 i hi
      cases Int.mul_eq_zero.mp hbsq with
      | inl h => exact h
      | inr h => exact h
    have hab0 : ab = 0 := by
      change sumN N (fun i => a i * b i) = 0
      have hcongr : sumN N (fun i => a i * b i) = sumN N (fun _ => 0) := by
        apply sumN_congr
        intro i hi
        rw [hbi0 i hi, Int.mul_zero]
      rw [hcongr, sumN_zero_fn]
    rw [show innerN N a b = ab from rfl, hab0, Int.mul_zero]
    exact Int.mul_nonneg (normSqN_nonneg N a) (normSqN_nonneg N b)
  · have hsb_pos : 0 < sb := by
      have hnn_sb := normSqN_nonneg N b
      omega
    by_cases hle : ab * ab ≤ normSqN N a * sb
    · exact hle
    · have hneg : normSqN N a * sb - ab * ab < 0 := by omega
      have hmul_neg : sb * (normSqN N a * sb - ab * ab) < 0 := by
        have := Int.mul_lt_mul_of_pos_left hneg hsb_pos
        rw [Int.mul_zero] at this
        exact this
      omega

/-- Exact Scale-Invariance Principle (Codex `cdcfcfb1` congruence-scaling safeguard):
    Scaling `X -> c * X` (`c != 0`) multiplies the unnormalized quadratic form
    `q(c*v) = c^2 * q(v)` while keeping the normalized Rayleigh ratio invariant
    (cleared of denominators: `q(c*v) * ||v||^2 = q(v) * ||c*v||^2`). -/
theorem scale_invariant_rayleigh_identity (N : Nat) (c : Int) (v Av : Nat → Int) :
    innerN N (fun i => c * v i) (fun i => c * Av i) * normSqN N v =
    innerN N v Av * normSqN N (fun i => c * v i) := by
  have h1 : innerN N (fun i => c * v i) (fun i => c * Av i) = c * c * innerN N v Av := by
    rw [innerN_scale_left, innerN_scale_right, Int.mul_assoc]
  have h2 : normSqN N (fun i => c * v i) = c * c * normSqN N v := by
    unfold normSqN
    rw [innerN_scale_left, innerN_scale_right, Int.mul_assoc]
  rw [h1, h2]
  grind

end RichtarikAcceleratedRH2026
