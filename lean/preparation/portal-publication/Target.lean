import Mathlib

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

/-- The average of the right moduli of a matrix and its adjoint. -/
noncomputable def BourinLeeCorollary24.symmetricModulus {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℝ) • (CFC.sqrt (Aᴴ * A) + CFC.sqrt (A * Aᴴ))

/-- Ordered Hermitian eigenvalues with multiplicity, indexed from zero and padded by zeros. -/
noncomputable def BourinLeeCorollary24.eigenvalue {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (k : ℕ) : ℝ :=
  if hk : k < n then
    hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm ⟨k, hk⟩)
  else 0

/-- A coefficient valid in every dimension, for every finite family and every index in the bound. -/
def BourinLeeCorollary24.UniformBound (c : ℝ) : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m →
    ∀ X : Fin m → Matrix (Fin n) (Fin n) ℂ,
      let totalModulus := BourinLeeCorollary24.symmetricModulus (∑ k, X k)
      let sumOfModuli := ∑ k, BourinLeeCorollary24.symmetricModulus (X k)
      ∃ (hTotal : totalModulus.IsHermitian) (hSum : sumOfModuli.IsHermitian),
        ∀ j : ℕ,
          BourinLeeCorollary24.eigenvalue hTotal (3 * j) ≤
            c * BourinLeeCorollary24.eigenvalue hSum j

/-- The eigenvalue subquestion of Bourin and Lee's Question 2.6. -/
def wishpool_target_prop : Prop :=
  IsLeast {c : ℝ | BourinLeeCorollary24.UniformBound c} (Real.sqrt 2)
