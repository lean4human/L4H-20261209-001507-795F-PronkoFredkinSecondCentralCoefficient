import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic

open scoped BigOperators

abbrev FredkinCoefficient.SpinWord (N : ℕ) := Fin N → Bool

abbrev FredkinCoefficient.Operator (N : ℕ) :=
  Matrix (SpinWord N) (SpinWord N) ℂ

def FredkinCoefficient.rank (N : ℕ) : ℕ := (N + 1) / 2

def FredkinCoefficient.upCount {N : ℕ} (word : SpinWord N) : ℕ :=
  (Finset.univ.filter fun j => word j = true).card

/-- The diagonal total spin on the full spin-word space, with true denoting spin up. -/
noncomputable def FredkinCoefficient.spinZ (N : ℕ) : Operator N :=
  Matrix.diagonal fun word => (upCount word : ℂ) - (N : ℂ) / 2

/-- The raising matrix from (3.1). For a given input and output word, the changes
at individual sites determine a unique summand. -/
noncomputable def FredkinCoefficient.raise (N : ℕ) : Operator N :=
  fun output input => if upCount input + 1 = upCount output then 1 else 0

def FredkinCoefficient.bracket {N : ℕ} (a b : Operator N) : Operator N :=
  a * b - b * a

/-- The pair in slot 0 is Σ⁺, Σ⁻. Subsequent slots are Λ⁺, Λ⁻, Φ⁺, Φ⁻, and so on. -/
noncomputable def FredkinCoefficient.pair (N : ℕ) : ℕ → Operator N × Operator N
  | 0 => (raise N, (raise N).transpose)
  | k + 1 =>
    let previous := pair N k
    let diagonal := bracket previous.1 previous.2
    (bracket diagonal previous.1, -bracket diagonal previous.2)

/-- Section 4.2 uses Cartan rows indexed by h and columns indexed by e.
The double entry on the final edge is above the diagonal for odd N. -/
def FredkinCoefficient.cartan {n : ℕ} (oddLength : Bool) (i j : Fin n) : ℂ :=
  (if i = j then 2 else 0) -
    (if next : i.val + 1 < n then
      if j = (⟨i.val + 1, next⟩ : Fin n) then
        if oddLength = true ∧ i.val + 2 = n then 2 else 1
      else 0
    else 0) -
    (if previous : 0 < i.val then
      if j = (⟨i.val - 1, by omega⟩ : Fin n) then
        if oddLength = false ∧ i.val + 1 = n then 2 else 1
      else 0
    else 0)

/-- Coefficient α₂ of (4.3), with the source's Cartan ordering. -/
def wishpool_target_prop : Prop :=
  ∀ (N : ℕ) (length : 5 ≤ N),
    ∀ (coefficients : Fin (FredkinCoefficient.rank N) → Fin (FredkinCoefficient.rank N) → ℂ)
      (e f h : Fin (FredkinCoefficient.rank N) → FredkinCoefficient.Operator N)
      (α : Fin (FredkinCoefficient.rank N) → ℂ) (p : FredkinCoefficient.Operator N),
      (∀ i, e i = ∑ k, coefficients i k • (FredkinCoefficient.pair N k.val).1) →
      (∀ i, f i = ∑ k, coefficients i k • (FredkinCoefficient.pair N k.val).2) →
      (∀ i, e i ≠ 0) →
      (∀ i j, FredkinCoefficient.bracket (e i) (f j) = if i = j then h i else 0) →
      (∀ i j, FredkinCoefficient.bracket (h i) (e j) =
        FredkinCoefficient.cartan (N % 2 == 1) i j • e j) →
      p = FredkinCoefficient.spinZ N - (∑ i, α i • h i) →
      FredkinCoefficient.bracket p (FredkinCoefficient.pair N 0).1 = 0 →
      FredkinCoefficient.bracket p (FredkinCoefficient.pair N 0).2 = 0 →
      α ⟨1, by unfold FredkinCoefficient.rank; omega⟩ = (N : ℂ) - 1
