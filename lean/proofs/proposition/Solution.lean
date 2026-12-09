import Target
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

open scoped BigOperators
open FredkinCoefficient

private theorem spinZ_raise (N : ℕ) : bracket (spinZ N) (raise N) = raise N := by
  ext output input
  simp only [bracket, Matrix.sub_apply, spinZ, Matrix.diagonal_mul, Matrix.mul_diagonal, raise]
  by_cases step : upCount input + 1 = upCount output
  · simp only [step, ite_true, mul_one, one_mul]
    push_cast [← step]
    ring
  · simp [step]

private theorem spinZ_lower (N : ℕ) :
    bracket (spinZ N) ((raise N).transpose) = -(raise N).transpose := by
  ext output input
  simp only [bracket, Matrix.sub_apply, spinZ, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.neg_apply, Matrix.transpose_apply, raise]
  by_cases step : upCount output + 1 = upCount input
  · simp only [step, ite_true, mul_one, one_mul]
    push_cast [← step]
    ring
  · simp [step]

private theorem bracket_jacobi {N : ℕ} (x y z : Operator N) :
    bracket x (bracket y z) = bracket (bracket x y) z + bracket y (bracket x z) := by
  unfold bracket
  noncomm_ring

private theorem bracket_neg {N : ℕ} (x y : Operator N) :
    bracket x (-y) = -bracket x y := by
  unfold bracket
  noncomm_ring

private theorem spinZ_pair (N k : ℕ) :
    bracket (spinZ N) (pair N k).1 = (pair N k).1 ∧
    bracket (spinZ N) (pair N k).2 = -(pair N k).2 := by
  induction k with
  | zero => exact ⟨spinZ_raise N, spinZ_lower N⟩
  | succ k ih =>
    let a := spinZ N
    let e := (pair N k).1
    let f := (pair N k).2
    have he : bracket a e = e := ih.1
    have hf : bracket a f = -f := ih.2
    have hd : bracket a (bracket e f) = 0 := by
      rw [bracket_jacobi, he, hf]
      simp [bracket, mul_neg, neg_mul]
    change bracket a (bracket (bracket e f) e) = bracket (bracket e f) e ∧
      bracket a (-bracket (bracket e f) f) = -(-bracket (bracket e f) f)
    constructor
    · rw [bracket_jacobi, hd, he]
      simp [bracket]
    · rw [bracket_neg, bracket_jacobi, hd, hf, bracket_neg]
      simp [bracket]

private theorem central_pair {N : ℕ} (p : Operator N)
    (positive : bracket p (pair N 0).1 = 0) (negative : bracket p (pair N 0).2 = 0)
    (k : ℕ) : bracket p (pair N k).1 = 0 ∧ bracket p (pair N k).2 = 0 := by
  induction k with
  | zero => exact ⟨positive, negative⟩
  | succ k ih =>
    let e := (pair N k).1
    let f := (pair N k).2
    have diagonal : bracket p (bracket e f) = 0 := by
      rw [bracket_jacobi, show bracket p e = 0 from ih.1, show bracket p f = 0 from ih.2]
      simp [bracket]
    change bracket p (bracket (bracket e f) e) = 0 ∧
      bracket p (-bracket (bracket e f) f) = 0
    constructor
    · rw [bracket_jacobi, diagonal, show bracket p e = 0 from ih.1]
      simp [bracket]
    · rw [bracket_neg, bracket_jacobi, diagonal, show bracket p f = 0 from ih.2]
      simp [bracket]

private theorem comm_sum_left {N n : ℕ} (c : Fin n → ℂ)
    (a : Fin n → Operator N) (b : Operator N) :
    bracket (∑ i, c i • a i) b = ∑ i, c i • bracket (a i) b := by
  simp only [bracket, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    smul_sub, Finset.sum_sub_distrib]

private theorem comm_sum_right {N n : ℕ} (a : Operator N)
    (c : Fin n → ℂ) (b : Fin n → Operator N) :
    bracket a (∑ i, c i • b i) = ∑ i, c i • bracket a (b i) := by
  simp only [bracket, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    smul_sub, Finset.sum_sub_distrib]

private theorem cartan_column_total {N n : ℕ} (oddLength : Bool)
    (e h : Fin n → Operator N) (α : Fin n → ℂ) (p : Operator N)
    (nonzero : ∀ j, e j ≠ 0) (grade : ∀ j, bracket (spinZ N) (e j) = e j)
    (root : ∀ i j, bracket (h i) (e j) = cartan oddLength i j • e j)
    (decomp : p = spinZ N - (∑ i, α i • h i))
    (central : ∀ j, bracket p (e j) = 0) (j : Fin n) :
    ∑ i, α i * cartan oddLength i j = 1 := by
  have comm_sub (a b c : Operator N) : bracket (a - b) c = bracket a c - bracket b c := by
    simp only [bracket, sub_mul, mul_sub]
    abel
  have hp := central j
  rw [decomp, comm_sub, grade, comm_sum_left] at hp
  simp only [root, smul_smul] at hp
  have factor (c : Fin n → ℂ) :
      (∑ i, c i • e j) = (∑ i, c i) • e j := by
    ext output input
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [factor, sub_eq_zero] at hp
  have he : (1 : ℂ) • e j = (∑ i, α i * cartan oddLength i j) • e j := by
    simpa only [one_smul] using hp
  exact (smul_left_injective ℂ (nonzero j) he).symm

/-- The row vector dual to α₂ has weight 2 beyond its first entry,
with the final entry halved in the odd case. -/
private def secondWeight {n : ℕ} (oddLength : Bool) (j : Fin n) : ℂ :=
  2 - (if j.val = 0 then 1 else 0) -
    (if oddLength = true ∧ j.val + 1 = n then 1 else 0)

private theorem cartan_weight {n : ℕ} (hn : 3 ≤ n) (oddLength : Bool) (i : Fin n) :
    (∑ j, cartan oddLength i j * secondWeight oddLength j) =
      if i.val = 1 then 1 else 0 := by
  have sum_delta (j : Fin n) (c : ℂ) :
      (∑ k : Fin n, (if k = j then c else 0) * secondWeight oddLength k) =
        c * secondWeight oddLength j := by
    simp [ite_mul]
  simp only [cartan, sub_mul, Finset.sum_sub_distrib]
  rw [show (∑ j : Fin n, (if i = j then (2 : ℂ) else 0) *
      secondWeight oddLength j) = 2 * secondWeight oddLength i by
    simpa only [eq_comm] using sum_delta i 2]
  have sum_neighbor (existsNeighbor : Prop) [Decidable existsNeighbor]
      (neighbor : existsNeighbor → Fin n) (c : ℂ) :
      (∑ j : Fin n, (if h : existsNeighbor then
        if j = neighbor h then c else 0 else 0) * secondWeight oddLength j) =
      if h : existsNeighbor then c * secondWeight oddLength (neighbor h) else 0 := by
    by_cases available : existsNeighbor
    · simp only [dite_eq_left available, sum_delta]
    · simp only [dite_eq_right available, zero_mul, Finset.sum_const_zero]
  rw [sum_neighbor, sum_neighbor]
  have hi := i.isLt
  by_cases hnxt : i.val + 1 < n
  · rw [dite_eq_left hnxt]
    by_cases hprv : 0 < i.val
    · rw [dite_eq_left hprv]
      have previous_first : i.val - 1 = 0 ↔ i.val = 1 := by omega
      have previous_not_last : i.val - 1 + 1 ≠ n := by omega
      have not_last : i.val + 1 ≠ n := by omega
      have next_last : i.val + 1 + 1 = n ↔ i.val + 2 = n := by omega
      simp only [secondWeight]
      simp only [Nat.ne_of_gt hprv, Nat.succ_ne_zero, previous_first, previous_not_last,
        not_last, next_last, and_false, ite_false]
      cases oddLength <;> simp only [Bool.false_eq_true, false_and, true_and, ite_false] <;>
        split_ifs <;> norm_num
    · rw [dite_eq_right hprv]
      have first : i.val = 0 := by omega
      have not_last : 1 ≠ n := by omega
      have not_penultimate : 2 ≠ n := by omega
      simp [secondWeight, first, not_last, not_penultimate]
      norm_num
  · have hprv : 0 < i.val := by omega
    rw [dite_eq_right hnxt, dite_eq_left hprv]
    have last : i.val + 1 = n := by omega
    have not_second : i.val ≠ 1 := by omega
    have previous_nonzero : i.val - 1 ≠ 0 := by omega
    have previous_not_last : i.val - 1 + 1 ≠ n := by omega
    simp only [secondWeight]
    cases oddLength <;>
      simp [Nat.ne_of_gt hprv, last, previous_nonzero, previous_not_last, not_second]
    all_goals norm_num

private theorem sum_secondWeight {n : ℕ} (hn : 3 ≤ n) (oddLength : Bool) :
    ∑ j : Fin n, secondWeight oddLength j = 2 * (n : ℂ) - 1 -
      (if oddLength = true then 1 else 0) := by
  let first : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have first_iff (j : Fin n) : j.val = 0 ↔ j = first := by
    simp [Fin.ext_iff, first]
  have last_iff (j : Fin n) : j.val + 1 = n ↔ j = last := by
    simp only [Fin.ext_iff, last]
    omega
  simp only [secondWeight, Finset.sum_sub_distrib, first_iff, last_iff]
  cases oddLength <;> simp [mul_comm]

private theorem coefficient_from_columns {n : ℕ} (hn : 3 ≤ n) (oddLength : Bool)
    (α : Fin n → ℂ) (columns : ∀ j, ∑ i, α i * cartan oddLength i j = 1) :
    α ⟨1, by omega⟩ = 2 * (n : ℂ) - 1 - (if oddLength = true then 1 else 0) := by
  calc
    α ⟨1, by omega⟩ =
        ∑ i, α i * ∑ j, cartan oddLength i j * secondWeight oddLength j := by
      simp only [cartan_weight hn]
      have idx (i : Fin n) : i.val = 1 ↔ i = (⟨1, by omega⟩ : Fin n) := by
        rw [Fin.ext_iff]
      simp [idx, mul_ite]
    _ = ∑ j, (∑ i, α i * cartan oddLength i j) * secondWeight oddLength j := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [columns, one_mul]
      exact sum_secondWeight hn oddLength

theorem wishpool_solution : wishpool_target_prop := by
  intro N length coefficients e f h α p e_def _ nonzero _ root decomp positive negative
  have grade (j : Fin (rank N)) : bracket (spinZ N) (e j) = e j := by
    rw [e_def j, comm_sum_right]
    simp only [(spinZ_pair N _).1]
  have central (j : Fin (rank N)) : bracket p (e j) = 0 := by
    rw [e_def j, comm_sum_right]
    simp [(central_pair p positive negative _).1]
  have hn : 3 ≤ rank N := by
    unfold rank
    omega
  have value := coefficient_from_columns hn (N % 2 == 1) α
    (cartan_column_total _ e h α p nonzero grade root decomp central)
  rw [value]
  simp only [beq_iff_eq]
  by_cases parity : N % 2 = 1
  · have count : N + 1 = 2 * rank N := by unfold rank; omega
    have cast_count := congrArg (fun n : ℕ => (n : ℂ)) count
    push_cast at cast_count
    simp only [parity, ite_true]
    rw [← cast_count]
    ring
  · have count : N = 2 * rank N := by unfold rank; omega
    have cast_count := congrArg (fun n : ℕ => (n : ℂ)) count
    push_cast at cast_count
    simp only [parity, ite_false, sub_zero, cast_count]
