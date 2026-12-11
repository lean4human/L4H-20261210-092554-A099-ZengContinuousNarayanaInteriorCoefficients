-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.Hankel.ContinuousNarayana.InteriorCoefficients

open D5.S3.Combinatorics.Hankel.ContinuousNarayana in
theorem wishpool_solution : wishpool_target_prop := by
  intro θ hθ r k _hk I J
  exact ⟨zengHankelMinor_eq_X_pow_mul_normalized hθ r I J,
    hankelTerms_degree_and_nonneg hθ r I J,
    coeff_zengHankelMinor hθ r I J,
    coeff_normalizedHankelMinor hθ r I J⟩
