-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.Hankel.ContinuousNarayana.InteriorCoefficients

open D5.S3.Combinatorics.Hankel.ContinuousNarayana

-- Compare the recursive recipes by their equations, keeping the full lists.
private theorem intervalTerms_eq_pinned (θ : ℝ) (r s n : ℕ) :
    ZengInterior.intervalTerms θ r s n = intervalTerms θ r s n := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    cases n with
    | zero => simp only [ZengInterior.intervalTerms, intervalTerms]
    | succ n =>
      rw [ZengInterior.intervalTerms, intervalTerms]
      refine congrArg₂ List.append ?_ ?_
      · rfl
      · unfold ZengInterior.sumTerms sumTerms
        refine congrArg (fun f : Fin n → List Contribution =>
          (Finset.univ : Finset (Fin n)).toList.flatMap f) ?_
        funext i
        rw [ih (n - (i.val + 1)) (by omega) (s + i.val + 2)] <;> rfl

private theorem peelFactorTerms_eq_pinned (b : ℕ → ℝ)
    (interval : ℕ → ℕ → List Contribution) {k : ℕ} (I J : Fin k ↪o ℕ) :
    ZengInterior.peelFactorTerms b interval I J = peelFactorTerms b interval I J := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp only [ZengInterior.peelFactorTerms, peelFactorTerms]
    | succ k =>
      rw [ZengInterior.peelFactorTerms, peelFactorTerms]
      split_ifs
      · exact ih k (by omega) _ _
      · rfl
      · rw [ih k (by omega)] <;> rfl
      · rfl
      · have hq := ZengInterior.commonLength_pos I J (by omega)
        have hm : k + 1 - ZengInterior.commonInitialLength I J (I 0) < k + 1 := by omega
        dsimp only
        rw [ih _ hm]
        rfl

private theorem borderedFactorTerms_eq_pinned (b : ℕ → ℝ)
    (interval : ℕ → ℕ → List Contribution) {M k : ℕ} (p : Fin M)
    (I J : Fin k ↪o Fin (M + 1)) :
    ZengInterior.borderedFactorTerms b interval p I J = borderedFactorTerms b interval p I J := by
  induction k with
  | zero => simp only [ZengInterior.borderedFactorTerms, borderedFactorTerms]
  | succ k ih =>
    rw [ZengInterior.borderedFactorTerms, borderedFactorTerms]
    split_ifs
    · exact ih _ _
    · rfl
    · rfl
    · exact peelFactorTerms_eq_pinned b interval _ _
    · rfl
    · exact peelFactorTerms_eq_pinned b interval _ _

private theorem borderedTerms_eq_pinned (θ : ℝ) (r : ℕ) {M k : ℕ} (p : Fin M)
    (I J : Fin k ↪o Fin (M + 1)) :
    ZengInterior.borderedTerms θ r p I J = borderedTerms θ r p I J := by
  have hinterval : ZengInterior.intervalTerms θ r = intervalTerms θ r :=
    funext fun s => funext fun n => intervalTerms_eq_pinned θ r s n
  rw [ZengInterior.borderedTerms, borderedTerms, hinterval, borderedFactorTerms_eq_pinned] <;> rfl

private theorem outputTerms_eq_pinned (θ : ℝ) (r : ℕ) {M k : ℕ}
    (I J : Fin k ↪o Fin (M + 1)) :
    ZengInterior.outputTerms θ r I J = outputTerms θ r I J := by
  cases M with
  | zero => simp only [ZengInterior.outputTerms, outputTerms]
  | succ n =>
    rw [ZengInterior.outputTerms, outputTerms]
    unfold ZengInterior.sumTerms sumTerms
    refine congrArg (fun f : (Fin n → MinorIndex (n + 2) k) → List Contribution =>
      (Finset.univ : Finset (Fin n → MinorIndex (n + 2) k)).toList.flatMap f) ?_
    funext chain
    let rows := Fin.cons (α := fun _ => Fin k ↪o Fin (n + 2)) I
      (fun q => (chain q).embedding)
    let cols := Fin.snoc (α := fun _ => Fin k ↪o Fin (n + 2))
      (fun q => (chain q).embedding) J
    change ZengInterior.prodTerms (List.ofFn fun p =>
        ZengInterior.borderedTerms θ r p (rows p) (cols p)) =
      ZengInterior.prodTerms (List.ofFn fun p => borderedTerms θ r p (rows p) (cols p))
    simp only [borderedTerms_eq_pinned]

private theorem hankelTerms_eq_pinned (θ : ℝ) (r : ℕ) {k : ℕ} (I J : Fin k ↪o ℕ) :
    ZengInterior.hankelTerms θ r I J = hankelTerms θ r I J := by
  unfold ZengInterior.hankelTerms hankelTerms
  simp only [outputTerms_eq_pinned] <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro θ hθ r k _hk I J
  dsimp only
  rw [hankelTerms_eq_pinned]
  exact ⟨zengHankelMinor_eq_X_pow_mul_normalized hθ r I J,
    hankelTerms_degree_and_nonneg hθ r I J,
    coeff_zengHankelMinor hθ r I J,
    coeff_normalizedHankelMinor hθ r I J⟩
