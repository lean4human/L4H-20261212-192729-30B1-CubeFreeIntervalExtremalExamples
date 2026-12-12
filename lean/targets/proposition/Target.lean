import Mathlib

def ProjectiveCubeFree {G : Type} [AddCommMonoid G] (A : Finset G) : Prop :=
  ¬ ∃ x y z : G, x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ x + y ∈ A ∧ x + z ∈ A ∧
    y + z ∈ A ∧ x + y + z ∈ A

def CubeIntervalExample (j : Fin 4) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun x =>
    if j = 0 then x % 3 ≠ 0
    else if j = 1 then N < 3 * x
    else if j = 2 then (N < 9 * x ∧ 9 * x ≤ 2 * N) ∨ 4 * N < 9 * x
    else x % 2 = 1 ∨ (x % 2 = 0 ∧ 2 * N < 3 * x)

def wishpool_target_prop : Prop :=
  ∀ j : Fin 4,
    (∀ N : ℕ, ProjectiveCubeFree (CubeIntervalExample j N)) ∧
    Filter.Tendsto (fun N : ℕ => ((CubeIntervalExample j N).card : ℝ) / N)
      Filter.atTop (nhds (2 / 3 : ℝ))
