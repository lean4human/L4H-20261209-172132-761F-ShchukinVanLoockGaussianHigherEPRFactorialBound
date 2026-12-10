import Mathlib

open scoped BigOperators

/-- The commutator matrix in the quadrature order (x_a, x_b, p_a, p_b). -/
noncomputable def shchukinVanLoockOmega (i j : Fin 4) : ℝ :=
  if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 1
  else if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then -1
  else 0

/-- The ordered centered second moment of two quadratures from Eq. (E2). -/
noncomputable def shchukinVanLoockOrderedCovariance
    (covarianceMatrix : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) : ℂ :=
  Complex.ofReal (covarianceMatrix i j) + Complex.I * Complex.ofReal (shchukinVanLoockOmega i j) / 2

/-- Real symmetry and the Gaussian physicality condition of Eq. (E2). -/
def shchukinVanLoockPhysical (covarianceMatrix : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  (∀ i j, covarianceMatrix i j = covarianceMatrix j i) ∧
    ∀ z : Fin 4 → ℂ,
      0 ≤ (∑ i : Fin 4, ∑ j : Fin 4,
        star (z i) * shchukinVanLoockOrderedCovariance covarianceMatrix i j * z j).re

/-- Choose one occurrence and keep the other letters in their original order. -/
def shchukinVanLoockPairChoices {α : Type} : List α → List (α × List α)
  | [] => []
  | x :: xs => (x, xs) :: (shchukinVanLoockPairChoices xs).map
      (fun (y, ys) => (y, x :: ys))

/-- Ordered Gaussian moments sum over singletons and pairs. Fuel bounds word length. -/
noncomputable def shchukinVanLoockWick {α : Type}
    (mean : α → ℂ) (cov : α → α → ℂ) : ℕ → List α → ℂ
  | _, [] => 1
  | 0, _ :: _ => 0
  | fuel + 1, x :: xs =>
      mean x * shchukinVanLoockWick mean cov fuel xs +
        ((shchukinVanLoockPairChoices xs).map
          (fun (y, ys) => cov x y * shchukinVanLoockWick mean cov fuel ys)).sum

/-- Gaussian expectation of an ordered word of linear combinations of quadratures. -/
noncomputable def shchukinVanLoockMoment (m : Fin 4 → ℝ)
    (covarianceMatrix : Matrix (Fin 4) (Fin 4) ℝ) (word : List (Fin 4 → ℂ)) : ℂ :=
  let mean := fun u : Fin 4 → ℂ => ∑ i : Fin 4, u i * Complex.ofReal (m i)
  let cov := fun (u v : Fin 4 → ℂ) => ∑ i : Fin 4, ∑ j : Fin 4,
    u i * shchukinVanLoockOrderedCovariance covarianceMatrix i j * v j
  shchukinVanLoockWick mean cov word.length word

/-- Coefficients of (R_q + phase * R_p) / sqrt(2) for phase equal to i or -i. -/
noncomputable def shchukinVanLoockMode (q p : Fin 4) (phase : ℂ) (i : Fin 4) : ℂ :=
  (if i = q then 1 else if i = p then phase else 0) / Complex.ofReal (Real.sqrt 2)

/-- The left-hand side of Eq. (79a) for sign s equal to 1 or -1. -/
noncomputable def shchukinVanLoockFactorialMoment (m : Fin 4 → ℝ)
    (covarianceMatrix : Matrix (Fin 4) (Fin 4) ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  let a := List.replicate n (shchukinVanLoockMode 0 2 Complex.I)
  let aAdj := List.replicate n (shchukinVanLoockMode 0 2 (-Complex.I))
  let b := List.replicate n (shchukinVanLoockMode 1 3 Complex.I)
  let bAdj := List.replicate n (shchukinVanLoockMode 1 3 (-Complex.I))
  let moment := shchukinVanLoockMoment m covarianceMatrix
  (moment (aAdj ++ a) +
    Complex.ofReal s * (moment (aAdj ++ bAdj) + moment (b ++ a)) +
    moment (b ++ bAdj)).re

/-- The Gaussian-state clause of the conjecture in arXiv:1511.08444v1, p. 10. -/
def wishpool_target_prop : Prop :=
  ∀ (m : Fin 4 → ℝ) (covarianceMatrix : Matrix (Fin 4) (Fin 4) ℝ),
    shchukinVanLoockPhysical covarianceMatrix →
      ∀ (n : ℕ), 3 ≤ n → ∀ (s : ℝ), (s = 1 ∨ s = -1) →
        (n.factorial : ℝ) ≤ shchukinVanLoockFactorialMoment m covarianceMatrix n s
