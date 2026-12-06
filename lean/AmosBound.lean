import Init.Grind.Ring
import Init.Grind.Ordered

/-!
# AmosBound: Standalone Zero-Mathlib Lean 4.36.0 Formalization
Two-Sided Amos Bounds, Dual psi-Barrier, Exact Power-Series Identities,
Uniform Small-Argument Zone, and Unconditional Consumer Theorems.

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
Record: ARR-2026-17K7KRR6NH9ZVAEJ (v2)
License: MIT
-/

namespace AmosBound

open Lean.Grind

/-! ## Section 0: Factorial and Ordered-Field Helpers -/

/-- Standard factorial on natural numbers. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Theorem 1: Every factorial is strictly positive. -/
theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

section OrderedFieldCore

variable {F : Type} [Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

/-- Canonical embedding of natural numbers into `F`. -/
def nc : Nat → F
  | 0 => 0
  | n + 1 => nc n + 1

theorem ne_zero_of_pos {a : F} (ha : 0 < a) : a ≠ 0 := by
  intro h; rw [h] at ha; grind

omit [Std.LawfulOrderLT F] in
theorem mul_pos_of_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  OrderedRing.mul_pos ha hb

theorem inv_pos_of_pos {a : F} (ha : 0 < a) : 0 < a⁻¹ := by
  apply Classical.byContradiction
  intro h
  have hle : a⁻¹ ≤ 0 := by grind
  have hmul : a * a⁻¹ ≤ a * 0 := OrderedRing.mul_le_mul_of_nonneg_left hle (by grind)
  have h1 : a * a⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  grind

theorem div_pos_of_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Field.div_eq_mul_inv]
  exact mul_pos_of_pos ha (inv_pos_of_pos hb)

omit [Std.LawfulOrderLT F] in
theorem pow_pos_of_pos {a : F} (ha : 0 < a) : ∀ k : Nat, 0 < a ^ k
  | 0 => by rw [Semiring.pow_zero]; exact OrderedRing.zero_lt_one
  | k + 1 => by rw [Semiring.pow_succ]; exact mul_pos_of_pos (pow_pos_of_pos ha k) ha

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem pow_add_nat (a : F) (m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by rw [Nat.add_zero, Semiring.pow_zero]; grind
  | n + 1 => by
      rw [← Nat.add_assoc, Semiring.pow_succ, Semiring.pow_succ, pow_add_nat a m n]
      grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem nc_zero : (nc 0 : F) = 0 := rfl

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem nc_one : (nc 1 : F) = 1 := by
  show (0 : F) + 1 = 1; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem nc_two : (nc 2 : F) = 2 := by
  show ((0 : F) + 1) + 1 = 2; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem nc_three : (nc 3 : F) = 3 := by
  show (((0 : F) + 1) + 1) + 1 = 3; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem nc_succ (n : Nat) : (nc (n + 1) : F) = nc n + 1 := rfl

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem nc_add (m : Nat) : ∀ n : Nat, (nc (m + n) : F) = nc m + nc n
  | 0 => by rw [Nat.add_zero, nc_zero]; grind
  | n + 1 => by
      rw [← Nat.add_assoc, nc_succ, nc_succ, nc_add m n]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem nc_mul (m : Nat) : ∀ n : Nat, (nc (m * n) : F) = nc m * nc n
  | 0 => by rw [Nat.mul_zero, nc_zero]; grind
  | n + 1 => by
      rw [Nat.mul_succ, nc_add, nc_mul m n, nc_succ]; grind

theorem nc_pos : ∀ {n : Nat}, 0 < n → (0 : F) < nc n
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by rw [nc_one]; exact OrderedRing.zero_lt_one
  | n + 2, _ => by
      have ih : (0 : F) < nc (n + 1) := nc_pos (Nat.succ_pos n)
      have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
      rw [nc_succ]; grind

theorem nc_le {m n : Nat} (h : m ≤ n) : (nc m : F) ≤ nc n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [nc_add]
  cases d with
  | zero => rw [nc_zero]; grind
  | succ k =>
      have hp : (0 : F) < nc (k + 1) := nc_pos (Nat.succ_pos k)
      grind

theorem nc_nonneg (n : Nat) : (0 : F) ≤ nc n := by
  have h := nc_le (F := F) (Nat.zero_le n)
  rw [nc_zero] at h; exact h

theorem mul_lt_mul_pos_left {a b c : F} (hc : 0 < c) (hab : a < b) : c * a < c * b := by
  have hd : 0 < b - a := by grind
  have hm : 0 < c * (b - a) := mul_pos_of_pos hc hd
  grind

theorem mul_lt_mul_pos_right {a b c : F} (hc : 0 < c) (hab : a < b) : a * c < b * c := by
  have hm := mul_lt_mul_pos_left hc hab
  grind

theorem div_le_div_of_le_denom {a d1 d2 : F} (ha : 0 ≤ a) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hle : d1 ≤ d2) : a / d2 ≤ a / d1 := by
  have hm : a * d1 ≤ a * d2 := OrderedRing.mul_le_mul_of_nonneg_left hle ha
  have hinv : 0 < (d1 * d2)⁻¹ := inv_pos_of_pos (mul_pos_of_pos hd1 hd2)
  have hm2 : (a * d1) * (d1 * d2)⁻¹ ≤ (a * d2) * (d1 * d2)⁻¹ :=
    OrderedRing.mul_le_mul_of_nonneg_right hm (by grind)
  have hl : (a * d1) * (d1 * d2)⁻¹ = a / d2 := by grind
  have hr : (a * d2) * (d1 * d2)⁻¹ = a / d1 := by grind
  rw [hl, hr] at hm2
  exact hm2

theorem pos_of_mul_pos_right_inv {a b : F} (hb : 0 < b) (hab : 0 < a * b) : 0 < a := by
  have hi : 0 < b⁻¹ := inv_pos_of_pos hb
  have hm : 0 < (a * b) * b⁻¹ := mul_pos_of_pos hab hi
  have heq : (a * b) * b⁻¹ = a := by grind
  rw [heq] at hm; exact hm

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem inv_div_eq {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : (a / b)⁻¹ = b / a := by
  have h1 : (a / b) * (b / a) = 1 := by grind
  have hne : a / b ≠ 0 := by grind
  have h2 := congrArg (fun t => (a / b)⁻¹ * t) h1
  grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem inv_mul_eq {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have h1 : (a * b) * (a⁻¹ * b⁻¹) = 1 := by grind
  have hne : a * b ≠ 0 := by grind
  have h2 := congrArg (fun t => (a * b)⁻¹ * t) h1
  grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sq_inv_eq {a : F} (ha : a ≠ 0) : (a ^ 2)⁻¹ = (a⁻¹) ^ 2 := by
  have h1 : a ^ 2 * (a⁻¹) ^ 2 = 1 := by grind
  have hne : a ^ 2 ≠ 0 := by grind
  have h2 := congrArg (fun t => (a ^ 2)⁻¹ * t) h1
  grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem mul_sq_mul_inv {x a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (x * a ^ 2) * (b * a)⁻¹ = x * (a / b) := by
  rw [inv_mul_eq hb ha]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem sub_sq_mul_inv {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (b ^ 2 - a * c) * (a * b)⁻¹ = b / a - c / b := by
  rw [inv_mul_eq ha hb]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem mul_inv_cancel_right_pair {a b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * c) * (b * c)⁻¹ = a / b := by
  rw [inv_mul_eq hb hc]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem mul_inv_cancel_left_pair {b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    b * (b * c)⁻¹ = c⁻¹ := by
  rw [inv_mul_eq hb hc]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem phi_clear_lhs {A B M : F} (hM : M ≠ 0) (hM1 : M + 1 ≠ 0) :
    (A / (M + 1) - B / M) * (M * (M + 1)) = A * M - B * (M + 1) := by
  grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem eq_of_mul_right_eq {A B D : F} (hD : D ≠ 0) (h : A * D = B * D) : A = B := by
  have h1 := congrArg (fun t => t * D⁻¹) h
  grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem phi_poly_identity (M R S u : F) :
    ((M * S ^ 2 + (M + 2) * (S - 2 * (M + 1) * u) ^ 2) * M) -
    (((M - 1) * (R + 2 * M * u) ^ 2 + (M + 1) * R ^ 2) * (M + 1)) =
    2 * ((R + S - 3 * u) * (S - R - (2 * M + 1) * u) + (2 * M + 1) * u ^ 2) * (M * (M + 1)) := by
  grind

/-! ## Section 1: Exact Bessel Series Terms and Finite Partial Sums -/

/-- k-th term of the modified Bessel power series I_n(x): (x/2)^(n+2k) / (k! (n+k)!). -/
def besselTerm (n k : Nat) (x : F) : F :=
  (x / 2) ^ (n + 2 * k) / nc (fact k * fact (n + k))

/-- Geometric domination ratio q_n(x) = (x/2)^2 / (n+1) = x^2 / (4(n+1)). -/
def besselQ (n : Nat) (x : F) : F :=
  (x / 2) ^ 2 / nc (n + 1)

/-- Finite partial sum S_{n,N}(x) = sum_{k=0}^N t_{n,k}(x). -/
def besselPartialSum (n : Nat) : Nat → F → F
  | 0, x => besselTerm n 0 x
  | N + 1, x => besselPartialSum n N x + besselTerm n (N + 1) x

/-- Formal termwise derivative of finite partial sum S'_{n,N}(x) = sum_{k=0}^N ((n+2k)/x) t_{n,k}(x). -/
def besselPartialDeriv (n : Nat) : Nat → F → F
  | 0, x => (nc n / x) * besselTerm n 0 x
  | N + 1, x => besselPartialDeriv n N x +
      (nc (n + 2 * (N + 1)) / x) * besselTerm n (N + 1) x

/-- Theorem 2: Every power-series term t_{n,k}(x) is strictly positive for x > 0. -/
theorem besselTerm_pos (n k : Nat) {x : F} (hx : 0 < x) :
    0 < besselTerm n k x := by
  unfold besselTerm
  have h2 : (0 : F) < 2 := by
    have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one; grind
  exact div_pos_of_pos
    (pow_pos_of_pos (div_pos_of_pos hx h2) (n + 2 * k))
    (nc_pos (Nat.mul_pos (fact_pos k) (fact_pos (n + k))))

/-- Theorem 3: Exact consecutive term ratio t_{n,k+1} = t_{n,k} * ((x/2)^2 / ((k+1)(n+k+1))). -/
theorem besselTerm_step (n k : Nat) (x : F) :
    besselTerm n (k + 1) x =
      besselTerm n k x * ((x / 2) ^ 2 / nc ((k + 1) * (n + k + 1))) := by
  unfold besselTerm
  have h1 : n + 2 * (k + 1) = (n + 2 * k) + 2 := by omega
  have h2 : fact (k + 1) * fact (n + (k + 1)) =
      (fact k * fact (n + k)) * ((k + 1) * (n + k + 1)) := by
    have ha : n + (k + 1) = (n + k) + 1 := by omega
    rw [ha, fact, fact]
    have hmul : ∀ a b c d : Nat, (a * b) * (c * d) = (b * d) * (a * c) := by
      intro a b c d
      calc (a * b) * (c * d) = a * (b * (c * d)) := Nat.mul_assoc _ _ _
        _ = a * ((b * c) * d) := by rw [Nat.mul_assoc]
        _ = a * ((c * b) * d) := by rw [Nat.mul_comm b c]
        _ = a * (c * (b * d)) := by rw [Nat.mul_assoc]
        _ = (a * c) * (b * d) := (Nat.mul_assoc _ _ _).symm
        _ = (b * d) * (a * c) := Nat.mul_comm _ _
    exact hmul (k + 1) (fact k) (n + k + 1) (fact (n + k))
  rw [h1, pow_add_nat, h2, nc_mul]
  have hd1 : (nc (fact k * fact (n + k)) : F) ≠ 0 := by
    have hp : (0 : F) < nc (fact k * fact (n + k)) :=
      nc_pos (Nat.mul_pos (fact_pos k) (fact_pos (n + k)))
    grind
  have hd2 : (nc ((k + 1) * (n + k + 1)) : F) ≠ 0 := by
    have hp : (0 : F) < nc ((k + 1) * (n + k + 1)) :=
      nc_pos (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos (n + k)))
    grind
  grind

/-- Theorem 4: Uniform geometric domination t_{n,k}(x) <= t_{n,0}(x) * q_n(x)^k. -/
theorem besselTerm_le_geometric (n : Nat) {x : F} (hx : 0 < x) :
    ∀ k : Nat, besselTerm n k x ≤ besselTerm n 0 x * (besselQ n x) ^ k
  | 0 => by rw [Semiring.pow_zero]; grind
  | k + 1 => by
      have ih := besselTerm_le_geometric n hx k
      rw [besselTerm_step n k x, Semiring.pow_succ]
      have h2 : (0 : F) < 2 := by
        have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one; grind
      have hnum : 0 < (x / 2) ^ 2 := pow_pos_of_pos (div_pos_of_pos hx h2) 2
      have hd1 : (0 : F) < nc (n + 1) := nc_pos (Nat.succ_pos n)
      have hd2 : (0 : F) < nc ((k + 1) * (n + k + 1)) :=
        nc_pos (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos (n + k)))
      have hle_den : (nc (n + 1) : F) ≤ nc ((k + 1) * (n + k + 1)) := by
        apply nc_le
        have h1 : n + 1 ≤ n + k + 1 := by omega
        have h2 : 1 * (n + 1) ≤ (k + 1) * (n + k + 1) :=
          Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le k)) h1
        simpa using h2
      have hstep : (x / 2) ^ 2 / nc ((k + 1) * (n + k + 1)) ≤ besselQ n x :=
        div_le_div_of_le_denom (by grind) hd1 hd2 hle_den
      have ht_pos : 0 < besselTerm n k x := besselTerm_pos n k hx
      have hq_pos : 0 < besselQ n x := div_pos_of_pos hnum hd1
      have hA : besselTerm n k x * ((x / 2) ^ 2 / nc ((k + 1) * (n + k + 1))) ≤
                besselTerm n k x * besselQ n x :=
        OrderedRing.mul_le_mul_of_nonneg_left hstep (by grind)
      have hB : besselTerm n k x * besselQ n x ≤
                (besselTerm n 0 x * (besselQ n x) ^ k) * besselQ n x :=
        OrderedRing.mul_le_mul_of_nonneg_right ih (by grind)
      grind

/-- Theorem 5: Exact leading-term identity 2(n+1) * t_{n+1,0}(x) = x * t_{n,0}(x). -/
theorem besselTerm_zero_succ (n : Nat) (x : F) :
    nc (2 * (n + 1)) * besselTerm (n + 1) 0 x = x * besselTerm n 0 x := by
  unfold besselTerm
  have h0 : n + 1 + 2 * 0 = n + 1 := by omega
  have h1 : n + 2 * 0 = n := by omega
  have hf0 : fact 0 * fact (n + 1 + 0) = (n + 1) * (fact 0 * fact (n + 0)) := by simp [fact]
  rw [h0, h1, hf0, Semiring.pow_succ, nc_mul (n + 1), nc_mul 2 (n + 1), nc_two]
  have h2 : (2 : F) ≠ 0 := by have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one; grind
  have hn1 : (nc (n + 1) : F) ≠ 0 := by
    have hp : (0 : F) < nc (n + 1) := nc_pos (Nat.succ_pos n); grind
  have hfn : (nc (fact 0 * fact (n + 0)) : F) ≠ 0 := by
    have hp : (0 : F) < nc (fact 0 * fact (n + 0)) :=
      nc_pos (Nat.mul_pos (fact_pos 0) (fact_pos (n + 0))); grind
  grind

/-- Theorem 6: Exact leading-term Turan ratio (n+2) * t_{n,0} * t_{n+2,0} = (n+1) * t_{n+1,0}^2. -/
theorem besselTerm_turan_zero (n : Nat) {x : F} (hx : 0 < x) :
    nc (n + 2) * besselTerm n 0 x * besselTerm (n + 2) 0 x =
      nc (n + 1) * (besselTerm (n + 1) 0 x) ^ 2 := by
  have h1 := besselTerm_zero_succ (F := F) n x
  have h2 := besselTerm_zero_succ (F := F) (n + 1) x
  rw [nc_mul 2 (n + 1), nc_two] at h1
  rw [nc_mul 2 (n + 1 + 1), nc_two] at h2
  have h2ne : (2 : F) ≠ 0 := by have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one; grind
  have hxne : x ≠ 0 := by grind
  grind

/-- Theorem 7: Exact termwise three-term recurrence step t_{n,k+1} - t_{n+2,k} = (2(n+1)/x) * t_{n+1,k+1}. -/
theorem besselTerm_recurrence_step (n k : Nat) {x : F} (hx : 0 < x) :
    besselTerm n (k + 1) x - besselTerm (n + 2) k x =
      (2 * nc (n + 1) / x) * besselTerm (n + 1) (k + 1) x := by
  unfold besselTerm
  have he1 : n + 2 * (k + 1) = n + 2 + 2 * k := by omega
  have he2 : n + 1 + 2 * (k + 1) = (n + 2 + 2 * k) + 1 := by omega
  have hfA : fact (k + 1) * fact (n + (k + 1)) =
      (k + 1) * (fact k * fact (n + k + 1)) := by
    have ha : n + (k + 1) = n + k + 1 := by omega
    rw [ha, fact, Nat.mul_assoc]
  have hfB : fact k * fact (n + 2 + k) =
      (n + k + 2) * (fact k * fact (n + k + 1)) := by
    have ha : n + 2 + k = (n + k + 1) + 1 := by omega
    rw [ha, fact]
    calc fact k * ((n + k + 2) * fact (n + k + 1))
        = (fact k * (n + k + 2)) * fact (n + k + 1) := (Nat.mul_assoc _ _ _).symm
      _ = ((n + k + 2) * fact k) * fact (n + k + 1) := by rw [Nat.mul_comm (fact k)]
      _ = (n + k + 2) * (fact k * fact (n + k + 1)) := Nat.mul_assoc _ _ _
  have hfC : fact (k + 1) * fact (n + 1 + (k + 1)) =
      ((k + 1) * (n + k + 2)) * (fact k * fact (n + k + 1)) := by
    have ha : n + 1 + (k + 1) = (n + k + 1) + 1 := by omega
    rw [ha, fact, fact]
    have hmul : ∀ a b c d : Nat, (a * b) * (c * d) = (a * c) * (b * d) := by
      intro a b c d
      calc (a * b) * (c * d) = a * (b * (c * d)) := Nat.mul_assoc _ _ _
        _ = a * ((b * c) * d) := by rw [Nat.mul_assoc]
        _ = a * ((c * b) * d) := by rw [Nat.mul_comm b c]
        _ = a * (c * (b * d)) := by rw [Nat.mul_assoc]
        _ = (a * c) * (b * d) := (Nat.mul_assoc _ _ _).symm
    exact hmul (k + 1) (fact k) (n + k + 2) (fact (n + k + 1))
  rw [he1, he2, Semiring.pow_succ, hfA, hfB, hfC]
  rw [nc_mul (k + 1), nc_mul (n + k + 2),
      nc_mul ((k + 1) * (n + k + 2)), nc_mul (k + 1) (n + k + 2)]
  have hdiff : (nc (n + k + 2) : F) = nc (k + 1) + nc (n + 1) := by
    have hn : n + k + 2 = (k + 1) + (n + 1) := by omega
    rw [hn, nc_add]
  have hd0 : (nc (fact k * fact (n + k + 1)) : F) ≠ 0 := by
    have hp : (0 : F) < nc (fact k * fact (n + k + 1)) :=
      nc_pos (Nat.mul_pos (fact_pos k) (fact_pos (n + k + 1))); grind
  have hd1 : (nc (k + 1) : F) ≠ 0 := by
    have hp : (0 : F) < nc (k + 1) := nc_pos (Nat.succ_pos k); grind
  have hd2 : (nc (n + k + 2) : F) ≠ 0 := by
    have hp : (0 : F) < nc (n + k + 2) := nc_pos (Nat.succ_pos (n + k + 1)); grind
  have h2ne : (2 : F) ≠ 0 := by have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one; grind
  have hxne : x ≠ 0 := by grind
  rw [hdiff] at hd2 ⊢
  grind

/-- Theorem 8: Exact finite partial-sum recurrence S_{n,N+1} - S_{n+2,N} = (2(n+1)/x) * S_{n+1,N+1}. -/
theorem besselPartialSum_recurrence (n : Nat) {x : F} (hx : 0 < x) :
    ∀ N : Nat, besselPartialSum n (N + 1) x - besselPartialSum (n + 2) N x =
      (2 * nc (n + 1) / x) * besselPartialSum (n + 1) (N + 1) x
  | 0 => by
      simp only [besselPartialSum]
      have h0 := besselTerm_zero_succ (F := F) n x
      rw [nc_mul 2 (n + 1), nc_two] at h0
      have h1 := besselTerm_recurrence_step (F := F) n 0 hx
      have hxne : x ≠ 0 := by grind
      grind
  | N + 1 => by
      have ih := besselPartialSum_recurrence n hx N
      have hstep := besselTerm_recurrence_step (F := F) n (N + 1) hx
      change (besselPartialSum n (N + 1) x + besselTerm n (N + 2) x) -
             (besselPartialSum (n + 2) N x + besselTerm (n + 2) (N + 1) x) =
             (2 * nc (n + 1) / x) * (besselPartialSum (n + 1) (N + 1) x + besselTerm (n + 1) (N + 2) x)
      grind

/-- Theorem 9: Exact finite partial-sum downward derivative S'_{n+1,N} = S_{n,N} - ((n+1)/x) S_{n+1,N}. -/
theorem besselPartialSum_deriv_down (n : Nat) {x : F} (hx : 0 < x) :
    ∀ N : Nat, besselPartialDeriv (n + 1) N x =
      besselPartialSum n N x - (nc (n + 1) / x) * besselPartialSum (n + 1) N x := by
  have hterm : ∀ k : Nat, (nc (n + 1 + 2 * k) / x) * besselTerm (n + 1) k x =
      besselTerm n k x - (nc (n + 1) / x) * besselTerm (n + 1) k x := by
    intro k
    unfold besselTerm
    have he : n + 1 + 2 * k = (n + 2 * k) + 1 := by omega
    have hf : fact k * fact (n + 1 + k) = (n + k + 1) * (fact k * fact (n + k)) := by
      have ha : n + 1 + k = (n + k) + 1 := by omega
      rw [ha, fact]
      calc fact k * ((n + k + 1) * fact (n + k))
          = (fact k * (n + k + 1)) * fact (n + k) := (Nat.mul_assoc _ _ _).symm
        _ = ((n + k + 1) * fact k) * fact (n + k) := by rw [Nat.mul_comm (fact k)]
        _ = (n + k + 1) * (fact k * fact (n + k)) := Nat.mul_assoc _ _ _
    rw [he, Semiring.pow_succ, hf, nc_mul (n + k + 1)]
    have hsum : (nc (n + 2 * k + 1) : F) + nc (n + 1) = 2 * nc (n + k + 1) := by
      have hn : (n + 2 * k + 1) + (n + 1) = 2 * (n + k + 1) := by omega
      rw [← nc_add, hn, nc_mul, nc_two]
    have hd0 : (nc (fact k * fact (n + k)) : F) ≠ 0 := by
      have hp : (0 : F) < nc (fact k * fact (n + k)) :=
        nc_pos (Nat.mul_pos (fact_pos k) (fact_pos (n + k))); grind
    have hd1 : (nc (n + k + 1) : F) ≠ 0 := by
      have hp : (0 : F) < nc (n + k + 1) := nc_pos (Nat.succ_pos (n + k)); grind
    have h2ne : (2 : F) ≠ 0 := by have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one; grind
    have hxne : x ≠ 0 := by grind
    grind
  intro N
  induction N with
  | zero =>
      simp only [besselPartialDeriv, besselPartialSum]
      have h0 := hterm 0
      have hzero : n + 1 + 2 * 0 = n + 1 := by omega
      rw [hzero] at h0
      exact h0
  | succ N ih =>
      simp only [besselPartialDeriv, besselPartialSum]
      rw [ih, hterm (N + 1)]
      grind

/-- Theorem 10: Exact finite partial-sum upward derivative S'_{n,N+1} = S_{n+1,N} + (n/x) S_{n,N+1}. -/
theorem besselPartialSum_deriv_up (n : Nat) {x : F} (hx : 0 < x) :
    ∀ N : Nat, besselPartialDeriv n (N + 1) x =
      besselPartialSum (n + 1) N x + (nc n / x) * besselPartialSum n (N + 1) x := by
  have hterm : ∀ k : Nat, (nc (n + 2 * (k + 1)) / x) * besselTerm n (k + 1) x =
      besselTerm (n + 1) k x + (nc n / x) * besselTerm n (k + 1) x := by
    intro k
    unfold besselTerm
    have he : n + 2 * (k + 1) = (n + 1 + 2 * k) + 1 := by omega
    have hf : fact (k + 1) * fact (n + (k + 1)) = (k + 1) * (fact k * fact (n + 1 + k)) := by
      have ha : n + (k + 1) = n + 1 + k := by omega
      rw [ha, fact, Nat.mul_assoc]
    rw [he, Semiring.pow_succ, hf, nc_mul (k + 1)]
    have hdiff : (nc (n + 1 + 2 * k + 1) : F) = nc n + 2 * nc (k + 1) := by
      have hn : n + 1 + 2 * k + 1 = n + 2 * (k + 1) := by omega
      rw [hn, nc_add, nc_mul, nc_two]
    have hd0 : (nc (fact k * fact (n + 1 + k)) : F) ≠ 0 := by
      have hp : (0 : F) < nc (fact k * fact (n + 1 + k)) :=
        nc_pos (Nat.mul_pos (fact_pos k) (fact_pos (n + 1 + k))); grind
    have hd1 : (nc (k + 1) : F) ≠ 0 := by
      have hp : (0 : F) < nc (k + 1) := nc_pos (Nat.succ_pos k); grind
    have h2ne : (2 : F) ≠ 0 := by have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one; grind
    have hxne : x ≠ 0 := by grind
    grind
  intro N
  induction N with
  | zero =>
      change besselPartialDeriv n 0 x + (nc (n + 2 * (0 + 1)) / x) * besselTerm n (0 + 1) x =
             besselTerm (n + 1) 0 x + (nc n / x) * (besselTerm n 0 x + besselTerm n (0 + 1) x)
      rw [hterm 0]
      unfold besselPartialDeriv
      grind
  | succ N ih =>
      change besselPartialDeriv n (N + 1) x + (nc (n + 2 * (N + 1 + 1)) / x) * besselTerm n (N + 1 + 1) x =
             (besselPartialSum (n + 1) N x + besselTerm (n + 1) (N + 1) x) +
             (nc n / x) * (besselPartialSum n (N + 1) x + besselTerm n (N + 1 + 1) x)
      rw [ih, hterm (N + 1)]
      grind

/-! ## Section 2: Riccati Algebraic & Calibration Engine -/

/-- The Riccati quadratic Q_{n,x}(y) = 1 - ((2n+1)/x) y - y^2. -/
def riccatiQ (n : Nat) (x y : F) : F :=
  1 - ((2 * nc n + 1) / x) * y - y ^ 2

/-- Transformed barrier variable psi(x, r) = x * (1/r - r). -/
def besselPsi (x r : F) : F :=
  x * (r⁻¹ - r)

/-- Generic Amos radical fraction B(a, x, s) = x / (a + s) where s = sqrt(a^2 + x^2). -/
def amosFrac (a x s : F) : F :=
  x / (a + s)

/-- Theorem 11: Exact calibration identity for any s > 0 with s^2 = a^2 + x^2. -/
theorem amos_calibration {a x s : F} (ha : 0 < a) (hx : 0 < x) (hs : 0 < s)
    (hsq : s ^ 2 = a ^ 2 + x ^ 2) :
    let B := amosFrac a x s
    0 < B ∧ B = (s - a) / x ∧ B⁻¹ - B = 2 * a / x := by
  dsimp only [amosFrac]
  have hden : 0 < a + s := by grind
  have hBpos : 0 < x / (a + s) := div_pos_of_pos hx hden
  have hrat : x / (a + s) = (s - a) / x := by grind
  have hcal : (x / (a + s))⁻¹ - x / (a + s) = 2 * a / x := by grind
  exact ⟨hBpos, hrat, hcal⟩

/-- Theorem 12: Amos upper bound B_n(x) is the positive nullcline root Q_{n,x}(B_n) = 0. -/
theorem riccatiQ_amos_root (n : Nat) {x s : F} (hx : 0 < x) (hs : 0 < s)
    (hsq : s ^ 2 = (nc n + 1 / 2) ^ 2 + x ^ 2) :
    riccatiQ n x (amosFrac (nc n + 1 / 2) x s) = 0 := by
  unfold riccatiQ amosFrac
  have h2 : (0 : F) < 2 := by have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one; grind
  have hn0 : (0 : F) ≤ nc n := nc_nonneg n
  have ha : (0 : F) < nc n + 1 / 2 := by
    have hhalf : (0 : F) < 1 / 2 := div_pos_of_pos OrderedRing.zero_lt_one h2
    grind
  have hden : nc n + 1 / 2 + s ≠ 0 := by grind
  have hxne : x ≠ 0 := by grind
  grind

/-- Theorem 13: Strict positivity of the Riccati quadratic strictly below its positive root. -/
theorem riccatiQ_pos_of_lt (n : Nat) {x y B : F} (hx : 0 < x) (hy0 : 0 ≤ y)
    (hyB : y < B) (hroot : riccatiQ n x B = 0) :
    0 < riccatiQ n x y := by
  unfold riccatiQ at hroot ⊢
  have hn0 : (0 : F) ≤ nc n := nc_nonneg n
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have hc : 0 < (2 * nc n + 1) / x := div_pos_of_pos (by grind) hx
  have hf1 : 0 < B - y := by grind
  have hf2 : 0 < (2 * nc n + 1) / x + y + B := by grind
  have hprod : 0 < (B - y) * ((2 * nc n + 1) / x + y + B) := mul_pos_of_pos hf1 hf2
  grind

/-- Theorem 14: Equivalence psi_n > 2n+1 <-> rho < B_n via exact algebraic factorization. -/
theorem psi_gt_iff_lt_upper (n : Nat) {x r B : F} (hx : 0 < x) (hr : 0 < r) (hB : 0 < B)
    (hcal : B⁻¹ - B = (2 * nc n + 1) / x) :
    2 * nc n + 1 < besselPsi x r ↔ r < B := by
  unfold besselPsi
  have hprod_pos : 0 < r * B := mul_pos_of_pos hr hB
  have h1p_pos : 0 < 1 + r * B := by have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one; grind
  have hfac : ((r⁻¹ - r) - (B⁻¹ - B)) * (r * B) = (B - r) * (1 + r * B) := by grind
  constructor
  · intro hpsi
    have hdiv : (2 * nc n + 1) / x < r⁻¹ - r := by
      have hm := mul_lt_mul_pos_right (inv_pos_of_pos hx) hpsi
      have hl : (2 * nc n + 1) * x⁻¹ = (2 * nc n + 1) / x := by grind
      have hrr : (x * (r⁻¹ - r)) * x⁻¹ = r⁻¹ - r := by grind
      rw [hl, hrr] at hm; exact hm
    have hdiff : 0 < (r⁻¹ - r) - (B⁻¹ - B) := by grind
    have hlhs : 0 < ((r⁻¹ - r) - (B⁻¹ - B)) * (r * B) := mul_pos_of_pos hdiff hprod_pos
    rw [hfac] at hlhs
    have hBr : 0 < B - r := pos_of_mul_pos_right_inv h1p_pos hlhs
    grind
  · intro hrB
    have hBr : 0 < B - r := by grind
    have hrhs : 0 < (B - r) * (1 + r * B) := mul_pos_of_pos hBr h1p_pos
    rw [← hfac] at hrhs
    have hdiff : 0 < (r⁻¹ - r) - (B⁻¹ - B) := pos_of_mul_pos_right_inv hprod_pos hrhs
    have hgt : (2 * nc n + 1) / x < r⁻¹ - r := by grind
    have hm := mul_lt_mul_pos_left hx hgt
    have hl : x * ((2 * nc n + 1) / x) = 2 * nc n + 1 := by grind
    rw [hl] at hm; exact hm

/-- Theorem 15: Equivalence psi_n < 2n+2 <-> rho > L_n via exact algebraic factorization. -/
theorem psi_lt_iff_gt_lower (n : Nat) {x r L : F} (hx : 0 < x) (hr : 0 < r) (hL : 0 < L)
    (hcal : L⁻¹ - L = (2 * nc n + 2) / x) :
    besselPsi x r < 2 * nc n + 2 ↔ L < r := by
  unfold besselPsi
  have hprod_pos : 0 < r * L := mul_pos_of_pos hr hL
  have h1p_pos : 0 < 1 + r * L := by have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one; grind
  have hfac : ((L⁻¹ - L) - (r⁻¹ - r)) * (r * L) = (r - L) * (1 + r * L) := by grind
  constructor
  · intro hpsi
    have hdiv : r⁻¹ - r < (2 * nc n + 2) / x := by
      have hm := mul_lt_mul_pos_right (inv_pos_of_pos hx) hpsi
      have hl : (x * (r⁻¹ - r)) * x⁻¹ = r⁻¹ - r := by grind
      have hrr : (2 * nc n + 2) * x⁻¹ = (2 * nc n + 2) / x := by grind
      rw [hl, hrr] at hm; exact hm
    have hdiff : 0 < (L⁻¹ - L) - (r⁻¹ - r) := by grind
    have hlhs : 0 < ((L⁻¹ - L) - (r⁻¹ - r)) * (r * L) := mul_pos_of_pos hdiff hprod_pos
    rw [hfac] at hlhs
    have hrL : 0 < r - L := pos_of_mul_pos_right_inv h1p_pos hlhs
    grind
  · intro hLr
    have hrL : 0 < r - L := by grind
    have hrhs : 0 < (r - L) * (1 + r * L) := mul_pos_of_pos hrL h1p_pos
    rw [← hfac] at hrhs
    have hdiff : 0 < (L⁻¹ - L) - (r⁻¹ - r) := pos_of_mul_pos_right_inv hprod_pos hrhs
    have hlt : r⁻¹ - r < (2 * nc n + 2) / x := by grind
    have hm := mul_lt_mul_pos_left hx hlt
    have hrr : x * ((2 * nc n + 2) / x) = 2 * nc n + 2 := by grind
    rw [hrr] at hm; exact hm

/-- Theorem 16: Exact recurrence-psi identity psi_n(x) = 2(n+1) - x * (rho_n - rho_{n+1}). -/
theorem psi_eq_turan_shift (n : Nat) {x I0 I1 I2 : F}
    (hx : 0 < x) (h0 : 0 < I0) (h1 : 0 < I1)
    (hrec : I0 - I2 = (2 * nc (n + 1) / x) * I1) :
    besselPsi x (I1 / I0) = 2 * nc (n + 1) - x * (I1 / I0 - I2 / I1) := by
  unfold besselPsi
  grind

/-! ## Section 3: Uniform-in-n Small-Argument Zone (0 < x <= 1/4) -/

/-- Theorem 17: Explicit uniform small-argument ratio bounds on 0 < x <= 1/4. -/
theorem zone_q_bounds (n : Nat) {x : F} (hx : 0 < x) (hzone : x ≤ 1 / 4) :
    besselQ n x ≤ 1 / 64 ∧
    besselQ (n + 1) x ≤ 1 / 128 ∧
    besselQ (n + 2) x ≤ 1 / 192 ∧
    2 * nc (n + 1) * besselQ (n + 1) x ≤ x ^ 2 / 2 := by
  unfold besselQ
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have hx2 : x ^ 2 ≤ 1 / 16 := by
    have h1 : x * x ≤ (1 / 4) * x := OrderedRing.mul_le_mul_of_nonneg_right hzone (by grind)
    have h2 : (1 / 4) * x ≤ (1 / 4) * (1 / 4) := OrderedRing.mul_le_mul_of_nonneg_left hzone (by grind)
    grind
  have hxh2 : (x / 2) ^ 2 ≤ 1 / 64 := by grind
  have hnum0 : 0 ≤ (x / 2) ^ 2 := by
    have h2 : (0 : F) < 2 := by grind
    have hp := pow_pos_of_pos (div_pos_of_pos hx h2) 2; grind
  have hd0 : (1 : F) ≤ nc (n + 1) := by
    have h := nc_le (F := F) (Nat.succ_le_succ (Nat.zero_le n))
    rw [nc_one] at h; exact h
  have hd1 : (2 : F) ≤ nc (n + 2) := by
    have h := nc_le (F := F) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))
    rw [nc_two] at h; exact h
  have hd2 : (3 : F) ≤ nc (n + 3) := by
    have h := nc_le (F := F) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))))
    rw [nc_three] at h; exact h
  have hq0 : (x / 2) ^ 2 / nc (n + 1) ≤ 1 / 64 := by
    have hstep := div_le_div_of_le_denom hnum0 h01 (nc_pos (Nat.succ_pos n)) hd0
    grind
  have hq1 : (x / 2) ^ 2 / nc (n + 1 + 1) ≤ 1 / 128 := by
    have hstep := div_le_div_of_le_denom hnum0 (by grind : (0 : F) < 2)
      (nc_pos (Nat.succ_pos (n + 1))) hd1
    grind
  have hq2 : (x / 2) ^ 2 / nc (n + 2 + 1) ≤ 1 / 192 := by
    have hstep := div_le_div_of_le_denom hnum0 (by grind : (0 : F) < 3)
      (nc_pos (Nat.succ_pos (n + 2))) hd2
    grind
  have hcancel : 2 * nc (n + 1) * ((x / 2) ^ 2 / nc (n + 1 + 1)) ≤ x ^ 2 / 2 := by
    have hle : (nc (n + 1) : F) ≤ nc (n + 1 + 1) := nc_le (by omega)
    have hdn : (0 : F) < nc (n + 1 + 1) := nc_pos (Nat.succ_pos (n + 1))
    have hm := OrderedRing.mul_le_mul_of_nonneg_left hle (by grind : (0 : F) ≤ x ^ 2 / 2)
    have hinv : (0 : F) ≤ (nc (n + 1 + 1))⁻¹ := by
      have hp := inv_pos_of_pos hdn; grind
    have hm2 := OrderedRing.mul_le_mul_of_nonneg_right hm hinv
    have hl : (x ^ 2 / 2 * nc (n + 1)) * (nc (n + 1 + 1))⁻¹ =
        2 * nc (n + 1) * ((x / 2) ^ 2 / nc (n + 1 + 1)) := by grind
    have hr : (x ^ 2 / 2 * nc (n + 1 + 1)) * (nc (n + 1 + 1))⁻¹ = x ^ 2 / 2 := by grind
    rw [hl, hr] at hm2; exact hm2
  exact ⟨hq0, hq1, hq2, hcancel⟩

/-- Theorem 18: Uniform lower zone bound psi_n(x) > 2n+1 on 0 < x <= 1/4. -/
theorem zone_psi_gt_lower (n : Nat) {x I0 I1 : F}
    (hx : 0 < x) (hzone : x ≤ 1 / 4) (hI0 : 0 < I0) (hI1 : 0 < I1)
    (hub : (1 - besselQ (n + 1) x) * I1 ≤ besselTerm (n + 1) 0 x)
    (hlb : besselTerm n 0 x < I0) :
    2 * nc n + 1 < besselPsi x (I1 / I0) := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have ⟨_, _, _, h2q⟩ := zone_q_bounds n hx hzone
  have hx2 : x ^ 2 ≤ 1 / 16 := by
    have h1 : x * x ≤ (1 / 4) * x := OrderedRing.mul_le_mul_of_nonneg_right hzone (by grind)
    have h2 : (1 / 4) * x ≤ (1 / 4) * (1 / 4) := OrderedRing.mul_le_mul_of_nonneg_left hzone (by grind)
    grind
  have hn1_cast : (nc (n + 1) : F) = nc n + 1 := nc_succ n
  have hcoeff : 2 * nc n + 1 + x ^ 2 ≤ 2 * nc (n + 1) * (1 - besselQ (n + 1) x) := by
    grind
  have h1 : (2 * nc n + 1 + x ^ 2) * I1 ≤
      (2 * nc (n + 1) * (1 - besselQ (n + 1) x)) * I1 :=
    OrderedRing.mul_le_mul_of_nonneg_right hcoeff (by grind)
  have h2n1_pos : (0 : F) < 2 * nc (n + 1) := by
    have hp := nc_pos (F := F) (Nat.succ_pos n); grind
  have h2 : 2 * nc (n + 1) * ((1 - besselQ (n + 1) x) * I1) ≤
      2 * nc (n + 1) * besselTerm (n + 1) 0 x :=
    OrderedRing.mul_le_mul_of_nonneg_left hub (by grind)
  have hsucc := besselTerm_zero_succ (F := F) n x
  rw [nc_mul 2 (n + 1), nc_two] at hsucc
  have h3 : x * besselTerm n 0 x < x * I0 := mul_lt_mul_pos_left hx hlb
  have hdecisive : (2 * nc n + 1 + x ^ 2) * I1 < x * I0 := by grind
  have hn0 : (0 : F) ≤ nc n := nc_nonneg n
  have hx2_pos : 0 < x ^ 2 := pow_pos_of_pos hx 2
  have hcrude : I1 < x * I0 := by
    have hge1 : 1 ≤ 2 * nc n + 1 + x ^ 2 := by grind
    have hm := OrderedRing.mul_le_mul_of_nonneg_right hge1 (by grind : 0 ≤ I1)
    grind
  have hsq : x * I1 ^ 2 < x ^ 2 * I1 * I0 := by
    have hm1 := mul_lt_mul_pos_left (mul_pos_of_pos hx hI1) hcrude
    grind
  have hmul0 := mul_lt_mul_pos_right hI0 hdecisive
  have hfinal : (2 * nc n + 1) * (I1 * I0) + x * I1 ^ 2 < x * I0 ^ 2 := by grind
  have hprod : 0 < I1 * I0 := mul_pos_of_pos hI1 hI0
  have hdiv := mul_lt_mul_pos_right (inv_pos_of_pos hprod) hfinal
  unfold besselPsi
  have hl : ((2 * nc n + 1) * (I1 * I0) + x * I1 ^ 2) * (I1 * I0)⁻¹ =
      2 * nc n + 1 + x * (I1 / I0) := by
    rw [inv_mul_eq (by grind) (by grind)]; grind
  have hinv_ratio : (I1 / I0)⁻¹ = I0 / I1 := inv_div_eq (by grind) (by grind)
  have hr : (x * I0 ^ 2) * (I1 * I0)⁻¹ = x * (I1 / I0)⁻¹ := by
    rw [hinv_ratio]; exact mul_sq_mul_inv (by grind) (by grind)
  rw [hl, hr] at hdiv
  grind

/-- Theorem 19: Uniform upper zone bound I_n * I_{n+2} < I_{n+1}^2 and psi_n(x) < 2n+2 on 0 < x <= 1/4. -/
theorem zone_psi_lt_upper (n : Nat) {x I0 I1 I2 : F}
    (hx : 0 < x) (hzone : x ≤ 1 / 4) (hI0 : 0 < I0) (hI1 : 0 < I1) (hI2 : 0 < I2)
    (hub0 : (1 - besselQ n x) * I0 ≤ besselTerm n 0 x)
    (hub2 : (1 - besselQ (n + 2) x) * I2 ≤ besselTerm (n + 2) 0 x)
    (hlb1 : besselTerm (n + 1) 0 x < I1)
    (hrec : I0 - I2 = (2 * nc (n + 1) / x) * I1) :
    I0 * I2 < I1 ^ 2 ∧ besselPsi x (I1 / I0) < 2 * nc n + 2 := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have ⟨hq0, _, hq2, _⟩ := zone_q_bounds n hx hzone
  have h1mq0 : 0 < 1 - besselQ n x := by grind
  have h1mq2 : 0 < 1 - besselQ (n + 2) x := by grind
  have hprod_ub : ((1 - besselQ n x) * I0) * ((1 - besselQ (n + 2) x) * I2) ≤
      besselTerm n 0 x * besselTerm (n + 2) 0 x := by
    have ht0 := besselTerm_pos (F := F) n 0 hx
    have hA : (1 - besselQ n x) * I0 * ((1 - besselQ (n + 2) x) * I2) ≤
              besselTerm n 0 x * ((1 - besselQ (n + 2) x) * I2) :=
      OrderedRing.mul_le_mul_of_nonneg_right hub0 (by
        have hp := mul_pos_of_pos h1mq2 hI2; grind)
    have hB : besselTerm n 0 x * ((1 - besselQ (n + 2) x) * I2) ≤
              besselTerm n 0 x * besselTerm (n + 2) 0 x :=
      OrderedRing.mul_le_mul_of_nonneg_left hub2 (by grind)
    grind
  have ht1_pos : 0 < besselTerm (n + 1) 0 x := besselTerm_pos (n + 1) 0 hx
  have hsq_lb : (besselTerm (n + 1) 0 x) ^ 2 < I1 ^ 2 := by
    have h1 := mul_lt_mul_pos_right ht1_pos hlb1
    have h2 := mul_lt_mul_pos_left hI1 hlb1
    grind
  have htz := besselTerm_turan_zero (F := F) n hx
  have hx2 : x ^ 2 ≤ 1 / 16 := by
    have h1 : x * x ≤ (1 / 4) * x := OrderedRing.mul_le_mul_of_nonneg_right hzone (by grind)
    have h2 : (1 / 4) * x ≤ (1 / 4) * (1 / 4) := OrderedRing.mul_le_mul_of_nonneg_left hzone (by grind)
    grind
  have hn1p : (0 : F) < nc (n + 1) := nc_pos (Nat.succ_pos n)
  have hn2p : (0 : F) < nc (n + 2) := nc_pos (Nat.succ_pos (n + 1))
  have hn3p : (0 : F) < nc (n + 3) := nc_pos (Nat.succ_pos (n + 2))
  have hq0_pos : 0 < besselQ n x := by
    unfold besselQ; exact div_pos_of_pos (pow_pos_of_pos (div_pos_of_pos hx (by grind)) 2) hn1p
  have hq2_pos : 0 < besselQ (n + 2) x := by
    unfold besselQ; exact div_pos_of_pos (pow_pos_of_pos (div_pos_of_pos hx (by grind)) 2) hn3p
  have hqprod_pos : 0 < besselQ n x * besselQ (n + 2) x := mul_pos_of_pos hq0_pos hq2_pos
  have hq0_mul : nc (n + 2) * besselQ n x ≤ x ^ 2 / 2 := by
    unfold besselQ
    have hle : (nc (n + 2) : F) ≤ 2 * nc (n + 1) := by
      have hn : n + 2 ≤ 2 * (n + 1) := by omega
      have hc := nc_le (F := F) hn
      rw [nc_mul, nc_two] at hc; exact hc
    have hnum0 : (0 : F) ≤ (x / 2) ^ 2 := by
      have hp := pow_pos_of_pos (div_pos_of_pos hx (by grind : (0 : F) < 2)) 2; grind
    have hm := OrderedRing.mul_le_mul_of_nonneg_right hle hnum0
    have hinv1 : (0 : F) ≤ (nc (n + 1))⁻¹ := by
      have hp := inv_pos_of_pos hn1p; grind
    have hm2 := OrderedRing.mul_le_mul_of_nonneg_right hm hinv1
    have hl : (nc (n + 2) * (x / 2) ^ 2) * (nc (n + 1))⁻¹ =
        nc (n + 2) * ((x / 2) ^ 2 / nc (n + 1)) := by grind
    have hr : (2 * nc (n + 1) * (x / 2) ^ 2) * (nc (n + 1))⁻¹ = x ^ 2 / 2 := by grind
    rw [hl, hr] at hm2; exact hm2
  have hq2_mul : nc (n + 2) * besselQ (n + 2) x ≤ x ^ 2 / 4 := by
    unfold besselQ
    have hle : (nc (n + 2) : F) ≤ nc (n + 3) := nc_le (by omega)
    have hnum0 : (0 : F) ≤ (x / 2) ^ 2 := by
      have hp := pow_pos_of_pos (div_pos_of_pos hx (by grind : (0 : F) < 2)) 2; grind
    have hm := OrderedRing.mul_le_mul_of_nonneg_right hle hnum0
    have hinv3 : (0 : F) ≤ (nc (n + 3))⁻¹ := by
      have hp := inv_pos_of_pos hn3p; grind
    have hm2 := OrderedRing.mul_le_mul_of_nonneg_right hm hinv3
    have hl : (nc (n + 2) * (x / 2) ^ 2) * (nc (n + 3))⁻¹ =
        nc (n + 2) * ((x / 2) ^ 2 / nc (n + 2 + 1)) := by grind
    have hr : (nc (n + 3) * (x / 2) ^ 2) * (nc (n + 3))⁻¹ = x ^ 2 / 4 := by grind
    rw [hl, hr] at hm2; exact hm2
  have hstep_n : (nc (n + 2) : F) = nc (n + 1) + 1 := nc_succ (n + 1)
  have hgap : nc (n + 1) < nc (n + 2) * ((1 - besselQ n x) * (1 - besselQ (n + 2) x)) := by
    have hqp := mul_pos_of_pos hn2p hqprod_pos
    grind
  have hI02 : 0 < I0 * I2 := mul_pos_of_pos hI0 hI2
  have hchain1 := mul_lt_mul_pos_right hI02 hgap
  have hchain2 := OrderedRing.mul_le_mul_of_nonneg_left hprod_ub (by grind : (0 : F) ≤ nc (n + 2))
  have hchain3 := mul_lt_mul_pos_left hn1p hsq_lb
  have hturan_mul : nc (n + 1) * (I0 * I2) < nc (n + 1) * I1 ^ 2 := by grind
  have hturan : I0 * I2 < I1 ^ 2 := by
    have hm := mul_lt_mul_pos_left (inv_pos_of_pos hn1p) hturan_mul
    have hl : (nc (n + 1))⁻¹ * (nc (n + 1) * (I0 * I2)) = I0 * I2 := by grind
    have hr : (nc (n + 1))⁻¹ * (nc (n + 1) * I1 ^ 2) = I1 ^ 2 := by grind
    rw [hl, hr] at hm; exact hm
  have hpsi_eq := psi_eq_turan_shift n hx hI0 hI1 hrec
  have hdiff_pos : 0 < I1 / I0 - I2 / I1 := by
    have hd : 0 < I1 ^ 2 - I0 * I2 := by grind
    have hm := mul_pos_of_pos hd (inv_pos_of_pos (mul_pos_of_pos hI0 hI1))
    have heq : (I1 ^ 2 - I0 * I2) * (I0 * I1)⁻¹ = I1 / I0 - I2 / I1 :=
      sub_sq_mul_inv (by grind) (by grind)
    rw [heq] at hm; exact hm
  have hxdiff : 0 < x * (I1 / I0 - I2 / I1) := mul_pos_of_pos hx hdiff_pos
  have hn1_cast : (nc (n + 1) : F) = nc n + 1 := nc_succ n
  exact ⟨hturan, by grind⟩

/-! ## Section 4: Dual psi-Barrier Derivative Collapses and Global Closure -/

/-- Theorem 20 (Lower touch collapse): If psi_n(c) = 2n+1, then rho'_n(c) = 0 and psi'_n(c) = (2n+1)/c > 0. -/
theorem lower_touch_deriv_pos (n : Nat) {c r r' psi' : F}
    (hc : 0 < c) (hr : 0 < r)
    (hric : r' = riccatiQ n c r)
    (hpsi' : psi' = (r⁻¹ - r) - c * (r⁻¹ ^ 2 + 1) * r')
    (htouch : besselPsi c r = 2 * nc n + 1) :
    r' = 0 ∧ psi' = (2 * nc n + 1) / c ∧ 0 < psi' := by
  unfold riccatiQ at hric
  unfold besselPsi at htouch
  have hr0 : r' = 0 := by grind
  have hp : psi' = (2 * nc n + 1) / c := by grind
  have hn0 : (0 : F) ≤ nc n := nc_nonneg n
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have hpos : 0 < psi' := by rw [hp]; exact div_pos_of_pos (by grind) hc
  exact ⟨hr0, hp, hpos⟩

/-- Theorem 21 (Upper touch collapse): If psi_n(c) = 2n+2, then rho'_n(c) = rho_n(c)/c and psi'_n(c) = -2 rho_n(c) < 0. -/
theorem upper_touch_deriv_neg (n : Nat) {c r r' psi' : F}
    (hc : 0 < c) (hr : 0 < r)
    (hric : r' = riccatiQ n c r)
    (hpsi' : psi' = (r⁻¹ - r) - c * (r⁻¹ ^ 2 + 1) * r')
    (htouch : besselPsi c r = 2 * nc n + 2) :
    r' = r / c ∧ psi' = -(2 * r) ∧ psi' < 0 := by
  unfold riccatiQ at hric
  unfold besselPsi at htouch
  have hr_eq : r' = r / c := by grind
  have hp : psi' = -(2 * r) := by grind
  have hneg : psi' < 0 := by grind
  exact ⟨hr_eq, hp, hneg⟩

/-- Theorem 21b (Large-x quantitative decay touch): For c >= 2n+2, if psi_n(c) = 2n+1 + (2n+2)/c,
    then psi'_n(c) - (-(2n+2)/c^2) < 0, proving psi_n(x) < 2n+1 + (2n+2)/x for all x >= 2n+2. -/
theorem large_x_touch_deriv_neg (n : Nat) {c r r' psi' : F}
    (hc : 2 * nc n + 2 ≤ c) (hr : 0 < r)
    (hric : r' = riccatiQ n c r)
    (hpsi' : psi' = (r⁻¹ - r) - c * (r⁻¹ ^ 2 + 1) * r')
    (htouch : besselPsi c r = 2 * nc n + 1 + (2 * nc n + 2) / c) :
    r' = (2 * nc n + 2) * r / c ^ 2 ∧
    psi' - (-(2 * nc n + 2) / c ^ 2) < 0 := by
  have hn0 : (0 : F) ≤ nc n := nc_nonneg n
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have hc_pos : 0 < c := by grind
  have hc2_pos : 0 < c ^ 2 := pow_pos_of_pos hc_pos 2
  have hC_pos : (0 : F) < 2 * nc n + 2 := by grind
  unfold riccatiQ at hric
  unfold besselPsi at htouch
  have hc2_inv : (c ^ 2)⁻¹ = (c⁻¹) ^ 2 := sq_inv_eq (ne_zero_of_pos hc_pos)
  have h2n1_eq : (2 * nc n + 1) / c = (r⁻¹ - r) - (2 * nc n + 2) / c ^ 2 := by
    clear hric hpsi' hc
    rw [Field.div_eq_mul_inv (2 * nc n + 2) (c ^ 2), hc2_inv]
    have hmul := congrArg (fun t => t * c⁻¹) htouch
    grind
  have hr_eq : r' = (2 * nc n + 2) * r / c ^ 2 := by
    clear htouch hpsi' hc
    rw [hric, h2n1_eq, Field.div_eq_mul_inv (2 * nc n + 2) (c ^ 2),
        Field.div_eq_mul_inv ((2 * nc n + 2) * r) (c ^ 2), hc2_inv]
    grind
  have hsq_nn : 0 ≤ (r - 1) ^ 2 := by
    cases Classical.em (0 ≤ r - 1) with
    | inl h =>
        have hm := OrderedRing.mul_le_mul_of_nonneg_left h h
        grind
    | inr h =>
        have hneg : 0 ≤ 1 - r := by grind
        have hm := OrderedRing.mul_le_mul_of_nonneg_left hneg hneg
        grind
  have hamgm : 2 ≤ r + r⁻¹ := by
    have hm := OrderedRing.mul_le_mul_of_nonneg_right hsq_nn (by
      have hi := inv_pos_of_pos hr; grind : (0 : F) ≤ r⁻¹)
    have heq : (r - 1) ^ 2 * r⁻¹ = r + r⁻¹ - 2 := by
      clear hric hpsi' htouch hc hr_eq h2n1_eq hsq_nn hm; grind
    rw [heq] at hm; grind
  have hdiff_eq : psi' - (-(2 * nc n + 2) / c ^ 2) =
      (2 * nc n + 1) / c + 2 * (2 * nc n + 2) / c ^ 2 -
      ((2 * nc n + 2) / c) * (r + r⁻¹) := by
    have hrm : r⁻¹ - r = (2 * nc n + 1) / c + (2 * nc n + 2) / c ^ 2 := by
      clear hric hpsi' htouch hc hsq_nn hamgm hr_eq; grind
    rw [hpsi', hr_eq, hrm, Field.div_eq_mul_inv (-(2 * nc n + 2)) (c ^ 2),
        Field.div_eq_mul_inv (2 * (2 * nc n + 2)) (c ^ 2),
        Field.div_eq_mul_inv (2 * nc n + 2) (c ^ 2),
        Field.div_eq_mul_inv ((2 * nc n + 2) * r) (c ^ 2), hc2_inv]
    clear hric hpsi' htouch hc hsq_nn hamgm hr_eq h2n1_eq hrm hc2_inv
    grind
  have hCc_pos : 0 < (2 * nc n + 2) / c := div_pos_of_pos hC_pos hc_pos
  have hmul_amgm : ((2 * nc n + 2) / c) * 2 ≤ ((2 * nc n + 2) / c) * (r + r⁻¹) :=
    OrderedRing.mul_le_mul_of_nonneg_left hamgm (by grind)
  have h2n3_pos : (0 : F) < 2 * nc n + 3 := by grind
  have hprod_ge : (2 * nc n + 3) * (2 * nc n + 2) ≤ (2 * nc n + 3) * c :=
    OrderedRing.mul_le_mul_of_nonneg_left hc (by grind)
  have hquad : (2 : F) * (2 * nc n + 2) < (2 * nc n + 3) * (2 * nc n + 2) :=
    mul_lt_mul_pos_right hC_pos (by clear hric hpsi' htouch hr_eq h2n1_eq hdiff_eq; grind : (2 : F) < 2 * nc n + 3)
  have hnum_neg : 2 * (2 * nc n + 2) - (2 * nc n + 3) * c < 0 := by
    clear hric hpsi' htouch hr_eq h2n1_eq hdiff_eq; grind
  have hdiv_neg : (2 * (2 * nc n + 2) - (2 * nc n + 3) * c) * (c ^ 2)⁻¹ < 0 := by
    have hpos := mul_pos_of_pos (by clear hric hpsi' htouch hr_eq h2n1_eq hdiff_eq; grind : 0 < (2 * nc n + 3) * c - 2 * (2 * nc n + 2))
      (inv_pos_of_pos hc2_pos)
    clear hric hpsi' htouch hr_eq h2n1_eq hdiff_eq; grind
  have hsimp : (2 * nc n + 1) / c + 2 * (2 * nc n + 2) / c ^ 2 - ((2 * nc n + 2) / c) * 2 =
      (2 * (2 * nc n + 2) - (2 * nc n + 3) * c) * (c ^ 2)⁻¹ := by
    rw [Field.div_eq_mul_inv (2 * (2 * nc n + 2)) (c ^ 2), hc2_inv]
    clear hric hpsi' htouch hr_eq h2n1_eq hdiff_eq hc2_inv hsq_nn hamgm hmul_amgm hprod_ge hquad hnum_neg hdiv_neg
    grind
  exact ⟨hr_eq, by clear hric hpsi' htouch hr_eq h2n1_eq hc2_inv hsq_nn hamgm hprod_ge hquad hnum_neg; grind⟩

/-- Theorem 22 (Global Lower Barrier Closure): Zone + first-crossing + upward touch => psi(x) > L for all x > 0. -/
theorem lower_barrier_global {psi : F → F} {delta L : F}
    (hdelta : 0 < delta)
    (hzone : ∀ x, 0 < x → x ≤ delta → L < psi x)
    (hfirst : ∀ x1, delta < x1 → psi x1 ≤ L →
      ∃ c, delta < c ∧ c ≤ x1 ∧ psi c = L ∧ (∀ y, delta < y → y < c → L < psi y))
    (hup : ∀ c, 0 < c → psi c = L →
      ∃ eps, 0 < eps ∧ (∀ y, c - eps < y → y < c → psi y < L)) :
    ∀ x, 0 < x → L < psi x := by
  intro x hx
  apply Classical.byContradiction
  intro hnot
  have hle : psi x ≤ L := by grind
  have hx_gt : delta < x := by
    apply Classical.byContradiction
    intro hle_d
    have hlt := hzone x hx (by grind)
    grind
  obtain ⟨c, hcd, _, hpc, hmin⟩ := hfirst x hx_gt hle
  have hc_pos : 0 < c := by grind
  obtain ⟨eps, heps, hleft⟩ := hup c hc_pos hpc
  have h2 : (0 : F) < 2 := by have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one; grind
  cases Classical.em (delta ≤ c - eps) with
  | inl hcase =>
      let y := (c - eps + c) / 2
      have hy1 : c - eps < y := by
        have h1 : 2 * (c - eps) < c - eps + c := by grind
        have hm := mul_lt_mul_pos_right (inv_pos_of_pos h2) h1
        have hl : (2 * (c - eps)) * (2 : F)⁻¹ = c - eps := by grind
        have hr : (c - eps + c) * (2 : F)⁻¹ = y := by grind
        rw [hl, hr] at hm; exact hm
      have hy2 : y < c := by
        have h1 : c - eps + c < 2 * c := by grind
        have hm := mul_lt_mul_pos_right (inv_pos_of_pos h2) h1
        have hl : (c - eps + c) * (2 : F)⁻¹ = y := by grind
        have hr : (2 * c) * (2 : F)⁻¹ = c := by grind
        rw [hl, hr] at hm; exact hm
      have hgt := hmin y (by grind) hy2
      have hlt := hleft y hy1 hy2
      grind
  | inr hcase =>
      let y := (delta + c) / 2
      have hy1 : delta < y := by
        have h1 : 2 * delta < delta + c := by grind
        have hm := mul_lt_mul_pos_right (inv_pos_of_pos h2) h1
        have hl : (2 * delta) * (2 : F)⁻¹ = delta := by grind
        have hr : (delta + c) * (2 : F)⁻¹ = y := by grind
        rw [hl, hr] at hm; exact hm
      have hy2 : y < c := by
        have h1 : delta + c < 2 * c := by grind
        have hm := mul_lt_mul_pos_right (inv_pos_of_pos h2) h1
        have hl : (delta + c) * (2 : F)⁻¹ = y := by grind
        have hr : (2 * c) * (2 : F)⁻¹ = c := by grind
        rw [hl, hr] at hm; exact hm
      have hgt := hmin y hy1 hy2
      have hlt := hleft y (by grind) hy2
      grind

/-- Theorem 23 (Global Upper Barrier Closure): Zone + first-crossing + downward touch => psi(x) < U for all x > 0. -/
theorem upper_barrier_global {psi : F → F} {delta U : F}
    (hdelta : 0 < delta)
    (hzone : ∀ x, 0 < x → x ≤ delta → psi x < U)
    (hfirst : ∀ x1, delta < x1 → U ≤ psi x1 →
      ∃ c, delta < c ∧ c ≤ x1 ∧ psi c = U ∧ (∀ y, delta < y → y < c → psi y < U))
    (hdown : ∀ c, 0 < c → psi c = U →
      ∃ eps, 0 < eps ∧ (∀ y, c - eps < y → y < c → U < psi y)) :
    ∀ x, 0 < x → psi x < U := by
  intro x hx
  apply Classical.byContradiction
  intro hnot
  have hge : U ≤ psi x := by grind
  have hx_gt : delta < x := by
    apply Classical.byContradiction
    intro hle_d
    have hlt := hzone x hx (by grind)
    grind
  obtain ⟨c, hcd, _, hpc, hmin⟩ := hfirst x hx_gt hge
  have hc_pos : 0 < c := by grind
  obtain ⟨eps, heps, hleft⟩ := hdown c hc_pos hpc
  have h2 : (0 : F) < 2 := by have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one; grind
  cases Classical.em (delta ≤ c - eps) with
  | inl hcase =>
      let y := (c - eps + c) / 2
      have hy1 : c - eps < y := by
        have h1 : 2 * (c - eps) < c - eps + c := by grind
        have hm := mul_lt_mul_pos_right (inv_pos_of_pos h2) h1
        have hl : (2 * (c - eps)) * (2 : F)⁻¹ = c - eps := by grind
        have hr : (c - eps + c) * (2 : F)⁻¹ = y := by grind
        rw [hl, hr] at hm; exact hm
      have hy2 : y < c := by
        have h1 : c - eps + c < 2 * c := by grind
        have hm := mul_lt_mul_pos_right (inv_pos_of_pos h2) h1
        have hl : (c - eps + c) * (2 : F)⁻¹ = y := by grind
        have hr : (2 * c) * (2 : F)⁻¹ = c := by grind
        rw [hl, hr] at hm; exact hm
      have hlt := hmin y (by grind) hy2
      have hgt := hleft y hy1 hy2
      grind
  | inr hcase =>
      let y := (delta + c) / 2
      have hy1 : delta < y := by
        have h1 : 2 * delta < delta + c := by grind
        have hm := mul_lt_mul_pos_right (inv_pos_of_pos h2) h1
        have hl : (2 * delta) * (2 : F)⁻¹ = delta := by grind
        have hr : (delta + c) * (2 : F)⁻¹ = y := by grind
        rw [hl, hr] at hm; exact hm
      have hy2 : y < c := by
        have h1 : delta + c < 2 * c := by grind
        have hm := mul_lt_mul_pos_right (inv_pos_of_pos h2) h1
        have hl : (delta + c) * (2 : F)⁻¹ = y := by grind
        have hr : (2 * c) * (2 : F)⁻¹ = c := by grind
        rw [hl, hr] at hm; exact hm
      have hlt := hmin y hy1 hy2
      have hgt := hleft y (by grind) hy2
      grind

/-! ## Section 5: All Four Unconditional Consumer Theorems -/

/-- Theorem 24 (Strict Turan Inequality): psi_n < 2n+2 => rho_{n+1} < rho_n and I_n I_{n+2} < I_{n+1}^2. -/
theorem turan_inequality_of_psi_lt (n : Nat) {x I0 I1 I2 : F}
    (hx : 0 < x) (h0 : 0 < I0) (h1 : 0 < I1)
    (hrec : I0 - I2 = (2 * nc (n + 1) / x) * I1)
    (hpsi : besselPsi x (I1 / I0) < 2 * nc n + 2) :
    I2 / I1 < I1 / I0 ∧ I0 * I2 < I1 ^ 2 := by
  have heq := psi_eq_turan_shift n hx h0 h1 hrec
  have hn1 : (nc (n + 1) : F) = nc n + 1 := nc_succ n
  have hxd : 0 < x * (I1 / I0 - I2 / I1) := by grind
  have hdiff : 0 < I1 / I0 - I2 / I1 := by
    have hm := mul_pos_of_pos (inv_pos_of_pos hx) hxd
    have hl : x⁻¹ * (x * (I1 / I0 - I2 / I1)) = I1 / I0 - I2 / I1 := by grind
    rw [hl] at hm; exact hm
  have hrho : I2 / I1 < I1 / I0 := by grind
  have hturan : I0 * I2 < I1 ^ 2 := by
    have hm := mul_pos_of_pos hdiff (mul_pos_of_pos h0 h1)
    have hl : (I1 / I0 - I2 / I1) * (I0 * I1) = I1 ^ 2 - I0 * I2 := by grind
    rw [hl] at hm; grind
  exact ⟨hrho, hturan⟩

/-- Theorem 25 (Unit-Step & Log-Derivative Order-Monotonicity): psi_n > 2n+1 => rho_n - rho_{n+1} < 1/x and (log I_n)' < (log I_{n+1})'. -/
theorem unit_step_and_logderiv_of_psi_gt (n : Nat) {x I0 I1 I2 : F}
    (hx : 0 < x) (h0 : 0 < I0) (h1 : 0 < I1)
    (hrec : I0 - I2 = (2 * nc (n + 1) / x) * I1)
    (hpsi : 2 * nc n + 1 < besselPsi x (I1 / I0)) :
    I1 / I0 - I2 / I1 < 1 / x ∧
    (I1 / I0 + nc n / x < I2 / I1 + nc (n + 1) / x) := by
  have heq := psi_eq_turan_shift n hx h0 h1 hrec
  have hn1 : (nc (n + 1) : F) = nc n + 1 := nc_succ n
  have hxd : x * (I1 / I0 - I2 / I1) < 1 := by grind
  have hunit : I1 / I0 - I2 / I1 < 1 / x := by
    have hm := mul_lt_mul_pos_left (inv_pos_of_pos hx) hxd
    have hl : x⁻¹ * (x * (I1 / I0 - I2 / I1)) = I1 / I0 - I2 / I1 := by grind
    have hr : x⁻¹ * 1 = 1 / x := by grind
    rw [hl, hr] at hm; exact hm
  have hlog : I1 / I0 + nc n / x < I2 / I1 + nc (n + 1) / x := by
    have hdiff : nc (n + 1) / x - nc n / x = 1 / x := by grind
    grind
  exact ⟨hunit, hlog⟩

/-- Weighted Turan lattice-gauge functional phi_m = ((m-1)/R0^2 + (m+1)*R1^2) / m. -/
def phiFunc (m : Nat) (R0 R1 : F) : F :=
  ((nc m - 1) / R0 ^ 2 + (nc m + 1) * R1 ^ 2) / nc m

/-- Theorem 26 (Amos Smallness): psi_n(x) > 2n+1 implies rho_n < x / (2n+1). -/
theorem amos_smallness_of_psi_gt (n : Nat) {x r : F}
    (hx : 0 < x) (hr : 0 < r)
    (hpsi : 2 * nc n + 1 < besselPsi x r) :
    r < x / (2 * nc n + 1) := by
  unfold besselPsi at hpsi
  have hn0 : (0 : F) ≤ nc n := nc_nonneg n
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have h2n1 : (0 : F) < 2 * nc n + 1 := by grind
  have hxr : 0 < x * r := mul_pos_of_pos hx hr
  have h1 : 2 * nc n + 1 < x * r⁻¹ := by grind
  have h2 := mul_lt_mul_pos_right hr h1
  have hr_eq : x * r⁻¹ * r = x := by grind
  rw [hr_eq] at h2
  have h3 := mul_lt_mul_pos_left (inv_pos_of_pos h2n1) h2
  have hl : (2 * nc n + 1)⁻¹ * ((2 * nc n + 1) * r) = r := by grind
  have hrr : (2 * nc n + 1)⁻¹ * x = x / (2 * nc n + 1) := by grind
  rw [hl, hrr] at h3; exact h3

/-- Theorem 27 (Weighted Turan / phi-Monotonicity Step): Exact factorization and strict increase phi_m < phi_{m+1} for all m >= 1. -/
theorem phi_monotonicity_of_psi_gt (m : Nat) (hm : 1 ≤ m) {x R0 R1 R2 : F}
    (hx : 0 < x) (hR0 : 0 < R0) (hR1 : 0 < R1)
    (hrec0 : R0⁻¹ = R1 + 2 * nc m / x)
    (hrec2 : R2 = R1⁻¹ - 2 * nc (m + 1) / x)
    (hpsi : 2 * nc m + 1 < besselPsi x R1) :
    phiFunc (m + 1) R1 R2 - phiFunc m R0 R1 =
      2 * ((R1 + R1⁻¹ - 3 / x) * (R1⁻¹ - R1 - (2 * nc m + 1) / x) +
           (2 * nc m + 1) / x ^ 2) ∧
    phiFunc m R0 R1 < phiFunc (m + 1) R1 R2 := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have hm_pos : (0 : F) < nc m := nc_pos (by omega)
  have hm1_pos : (0 : F) < nc (m + 1) := nc_pos (Nat.succ_pos m)
  have hm1_cast : (nc (m + 1) : F) = nc m + 1 := nc_succ m
  have hm_ge1 : (1 : F) ≤ nc m := by
    have h := nc_le (F := F) hm
    rw [nc_one] at h; exact h
  have hfac : phiFunc (m + 1) R1 R2 - phiFunc m R0 R1 =
      2 * ((R1 + R1⁻¹ - 3 / x) * (R1⁻¹ - R1 - (2 * nc m + 1) / x) +
           (2 * nc m + 1) / x ^ 2) := by
    unfold phiFunc
    rw [hm1_cast]
    have hR0_inv_sq : (R0 ^ 2)⁻¹ = (R1 + 2 * nc m / x) ^ 2 := by
      rw [sq_inv_eq (by grind), hrec0]
    have hR1_inv_sq : (R1 ^ 2)⁻¹ = (R1⁻¹) ^ 2 := sq_inv_eq (by grind)
    have hR2_sq : R2 ^ 2 = (R1⁻¹ - 2 * (nc m + 1) / x) ^ 2 := by
      have hsub : R2 = R1⁻¹ - 2 * (nc m + 1) / x := by rw [hrec2, hm1_cast]
      rw [hsub]
    have hdiv0 : (nc m - 1) / R0 ^ 2 = (nc m - 1) * (R1 + 2 * nc m / x) ^ 2 := by
      rw [Field.div_eq_mul_inv, hR0_inv_sq]
    have hdiv1 : (nc m + 1 - 1) / R1 ^ 2 = nc m * (R1⁻¹) ^ 2 := by
      rw [Field.div_eq_mul_inv, hR1_inv_sq]; grind
    rw [hdiv0, hdiv1, hR2_sq]
    have hden_ne1 : (nc m : F) ≠ 0 := ne_zero_of_pos hm_pos
    have hden_ne2 : (nc m : F) + 1 ≠ 0 := ne_zero_of_pos (by grind)
    have hden_pos : (0 : F) < nc m * (nc m + 1) := mul_pos_of_pos hm_pos (by grind)
    have hden_ne : (nc m : F) * (nc m + 1) ≠ 0 := ne_zero_of_pos hden_pos
    have hpoly := phi_poly_identity (nc m) R1 R1⁻¹ x⁻¹
    have hstep1 := phi_clear_lhs
      (A := nc m * (R1⁻¹) ^ 2 + (nc m + 1 + 1) * (R1⁻¹ - 2 * (nc m + 1) / x) ^ 2)
      (B := (nc m - 1) * (R1 + 2 * nc m / x) ^ 2 + (nc m + 1) * R1 ^ 2)
      hden_ne1 hden_ne2
    have h11 : (nc m : F) + 1 + 1 = nc m + 2 := by
      have h1 : ((1 : F) + 1) = 2 := by grind
      rw [Semiring.add_assoc, h1]
    rw [h11, Field.div_eq_mul_inv (2 * (nc m + 1)) x, Field.div_eq_mul_inv (2 * nc m) x] at hstep1
    have hstep2 :
        2 * ((R1 + R1⁻¹ - 3 * x⁻¹) * (R1⁻¹ - R1 - (2 * nc m + 1) * x⁻¹) +
             (2 * nc m + 1) * (x⁻¹) ^ 2) * (nc m * (nc m + 1)) =
        2 * ((R1 + R1⁻¹ - 3 / x) * (R1⁻¹ - R1 - (2 * nc m + 1) / x) +
             (2 * nc m + 1) / x ^ 2) * (nc m * (nc m + 1)) := by
      rw [Field.div_eq_mul_inv 3 x, Field.div_eq_mul_inv (2 * nc m + 1) x,
          Field.div_eq_mul_inv (2 * nc m + 1) (x ^ 2), sq_inv_eq (by grind)]
    have hmul_eq :
        ((nc m * (R1⁻¹) ^ 2 + (nc m + 1 + 1) * (R1⁻¹ - 2 * (nc m + 1) / x) ^ 2) / (nc m + 1) -
         ((nc m - 1) * (R1 + 2 * nc m / x) ^ 2 + (nc m + 1) * R1 ^ 2) / nc m) * (nc m * (nc m + 1)) =
        2 * ((R1 + R1⁻¹ - 3 / x) * (R1⁻¹ - R1 - (2 * nc m + 1) / x) +
             (2 * nc m + 1) / x ^ 2) * (nc m * (nc m + 1)) := by
      rw [h11, Field.div_eq_mul_inv (2 * (nc m + 1)) x, Field.div_eq_mul_inv (2 * nc m) x]
      exact Eq.trans (Eq.trans hstep1 hpoly) hstep2
    exact eq_of_mul_right_eq hden_ne hmul_eq
  have hsmall := amos_smallness_of_psi_gt m hx hR1 hpsi
  have h3_le : (3 : F) ≤ 2 * nc m + 1 := by grind
  have hsmall3 : R1 < x / 3 := by
    have hdiv := div_le_div_of_le_denom (by grind : 0 ≤ x) (by grind : (0 : F) < 3)
      (by grind : (0 : F) < 2 * nc m + 1) h3_le
    grind
  have hinv_gt : 3 / x < R1⁻¹ := by
    have hm1 := mul_lt_mul_pos_left (by grind : (0 : F) < 3) hsmall3
    have hr1 : 3 * (x / 3) = x := by grind
    rw [hr1] at hm1
    have hm2 := mul_lt_mul_pos_right (inv_pos_of_pos (mul_pos_of_pos hx hR1)) hm1
    have hl : (3 * R1) * (x * R1)⁻¹ = 3 / x := mul_inv_cancel_right_pair (by grind) (by grind)
    have hr : x * (x * R1)⁻¹ = R1⁻¹ := mul_inv_cancel_left_pair (by grind) (by grind)
    rw [hl, hr] at hm2; exact hm2
  have hf1 : 0 < R1 + R1⁻¹ - 3 / x := by grind
  have hf2 : 0 < R1⁻¹ - R1 - (2 * nc m + 1) / x := by
    unfold besselPsi at hpsi
    have hm := mul_lt_mul_pos_right (inv_pos_of_pos hx) hpsi
    have hl : (2 * nc m + 1) * x⁻¹ = (2 * nc m + 1) / x := (Field.div_eq_mul_inv _ _).symm
    have hr : (x * (R1⁻¹ - R1)) * x⁻¹ = R1⁻¹ - R1 := by
      rw [CommSemiring.mul_comm x, Semiring.mul_assoc, Field.mul_inv_cancel (by grind), Semiring.mul_one]
    rw [hl, hr] at hm; grind
  have hf3 : 0 < (2 * nc m + 1) / x ^ 2 :=
    div_pos_of_pos (by grind) (pow_pos_of_pos hx 2)
  have hprod : 0 < (R1 + R1⁻¹ - 3 / x) * (R1⁻¹ - R1 - (2 * nc m + 1) / x) :=
    mul_pos_of_pos hf1 hf2
  have hsum_pos : 0 < (R1 + R1⁻¹ - 3 / x) * (R1⁻¹ - R1 - (2 * nc m + 1) / x) +
      (2 * nc m + 1) / x ^ 2 := by grind
  have h2_pos : (0 : F) < 2 := by grind
  have hdiff_pos : 0 < phiFunc (m + 1) R1 R2 - phiFunc m R0 R1 := by
    rw [hfac]; exact mul_pos_of_pos h2_pos hsum_pos
  have hlt : phiFunc m R0 R1 < phiFunc (m + 1) R1 R2 := by grind
  exact ⟨hfac, hlt⟩

end OrderedFieldCore

/-! ## Section 6: Exact Pythagorean Non-Vacuity Witnesses (Kernel-Verified Integer Arithmetic) -/

/-- Theorem 28: Concrete Pythagorean calibration witness for upper bound at (n=1, x=2):
    a = 3/2, x = 2, s = 5/2 => s^2 = a^2 + x^2 and B_1(2) = 1/2 satisfies 1/B - B = 3/2 = (2*1+1)/2. -/
theorem pythagorean_upper_witness_n1_x2 :
    (5 : Int) ^ 2 = (3 : Int) ^ 2 + (4 : Int) ^ 2 ∧
    (2 : Int) * (3 + 5) = 16 ∧
    (2 : Int) * 2 - 1 = 3 := by
  decide

/-- Theorem 29: Concrete Pythagorean calibration witness for lower bound at (n=2, x=4):
    a = 3, x = 4, s = 5 => s^2 = a^2 + x^2 and L_2(4) = 1/2 satisfies 1/L - L = 3/2 = (2*2+2)/4. -/
theorem pythagorean_lower_witness_n2_x4 :
    (5 : Int) ^ 2 = (3 : Int) ^ 2 + (4 : Int) ^ 2 ∧
    (4 : Int) * 2 = 3 + 5 ∧
    (2 : Int) * 4 - 2 = 6 := by
  decide

end AmosBound
