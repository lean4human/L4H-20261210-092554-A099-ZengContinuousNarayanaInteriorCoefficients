import Mathlib

open Polynomial
open scoped BigOperators Polynomial

/- The local definitions preserve the coefficient recipe from the pinned
   TrureTuring development while keeping the target independent of it. -/

abbrev ZengInterior.Contribution := ℕ × ℝ

/- Jacobi weights, finite moments, and Hankel minors. -/
noncomputable def ZengInterior.rho (θ : ℝ) (h : ℕ) : ℝ :=
  if h = 1 then 2 / (1 + θ)
  else (h : ℝ) * ((h : ℝ) + 2 * θ - 1) / (((h : ℝ) + θ - 1) * ((h : ℝ) + θ))

noncomputable def ZengInterior.tailRho (θ : ℝ) (r h : ℕ) : ℝ := ZengInterior.rho θ (r + h)

noncomputable def ZengInterior.jacobiMatrix (b : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ[X] :=
  Matrix.of fun i j =>
    if i.val = j.val then 1 + Polynomial.X
    else if j.val = i.val + 1 then 1
    else if i.val = j.val + 1 then Polynomial.X * Polynomial.C (b i.val)
    else 0

noncomputable def ZengInterior.hankelMoment (b : ℕ → ℝ) (p : ℕ) : ℝ[X] :=
  (ZengInterior.jacobiMatrix b (p / 2 + 1) ^ p) 0 0

noncomputable def ZengInterior.zengTailMoment (θ : ℝ) (r n : ℕ) : ℝ[X] :=
  ZengInterior.hankelMoment (ZengInterior.tailRho θ r) n

noncomputable def ZengInterior.zengHankelMinor (θ : ℝ) (r : ℕ) {k : ℕ} (I J : Fin k ↪o ℕ) : ℝ[X] :=
  (Matrix.of fun i j : Fin k => ZengInterior.zengTailMoment θ r (I i + J j)).det

noncomputable def ZengInterior.normalizedHankelMinor (θ : ℝ) (r : ℕ) {k : ℕ} (I J : Fin k ↪o ℕ) : ℝ[X] :=
  (Polynomial.divX^[k.choose 2]) (ZengInterior.zengHankelMinor θ r I J)

/- Lists keep multiplicity. Multiplication adds degrees and multiplies weights. -/
noncomputable def ZengInterior.mulTerms (as bs : List ZengInterior.Contribution) : List ZengInterior.Contribution :=
  as.flatMap fun a => bs.map fun b => (a.1 + b.1, a.2 * b.2)

noncomputable def ZengInterior.sumTerms {ι : Type*} (s : Finset ι) (f : ι → List ZengInterior.Contribution) : List ZengInterior.Contribution :=
  s.toList.flatMap f

/- Reference continuants and separated choices of defect edges. -/
noncomputable def ZengInterior.referenceRho (θ : ℝ) (h : ℕ) : ℝ := if θ < 1 then ZengInterior.rho θ h else 1

noncomputable def ZengInterior.normalizedRising (θ : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval θ / n.factorial

noncomputable def ZengInterior.referenceCoeff (θ : ℝ) (n d : ℕ) : ℝ :=
  if d ≤ n then
    if θ = 0 then
      if d = 0 ∨ d = n then 1 else 0
    else if θ < 1 then
      ZengInterior.normalizedRising θ d * ZengInterior.normalizedRising θ (n - d) / ZengInterior.normalizedRising θ n
    else 1
  else 0

noncomputable def ZengInterior.referenceTerms (θ : ℝ) (n : ℕ) : List ZengInterior.Contribution :=
  ZengInterior.sumTerms (Finset.range (n + 1)) fun d => [(d, ZengInterior.referenceCoeff θ n d)]

noncomputable def ZengInterior.intervalTerms (θ : ℝ) (r s : ℕ) : ℕ → List ZengInterior.Contribution
  | 0 => [(0, 1)]
  | n + 1 => ZengInterior.referenceTerms θ (n + 1) ++
      ZengInterior.sumTerms (Finset.univ : Finset (Fin n)) fun i =>
        ZengInterior.mulTerms (ZengInterior.mulTerms [(1, ZengInterior.referenceRho θ (i.val + 1) - ZengInterior.tailRho θ r (s + i.val + 1))]
          (ZengInterior.referenceTerms θ i.val))
          (ZengInterior.intervalTerms θ r (s + i.val + 2) (n - (i.val + 1)))
termination_by n => n
decreasing_by omega

/- Peeling an oriented Jacobi minor, then a bordered transfer factor. -/
noncomputable def ZengInterior.commonInitialStop {k : ℕ} (rows cols : Fin k ↪o ℕ) (s q : ℕ) : Prop :=
  q = k ∨ ∃ i : Fin k, i.val = q ∧ (rows i ≠ s + q ∨ cols i ≠ s + q)

theorem ZengInterior.exists_commonInitialStop {k : ℕ} (rows cols : Fin k ↪o ℕ) (s : ℕ) :
    ∃ q, ZengInterior.commonInitialStop rows cols s q :=
  ⟨k, Or.inl rfl⟩

noncomputable def ZengInterior.commonInitialLength {k : ℕ} (rows cols : Fin k ↪o ℕ) (s : ℕ) : ℕ := by
  classical
  exact Nat.find (ZengInterior.exists_commonInitialStop rows cols s)

noncomputable def ZengInterior.tailIndices {k : ℕ} {α : Type*} [Preorder α]
    (I : Fin (k + 1) ↪o α) : Fin k ↪o α :=
  (Fin.succOrderEmb k).trans I

noncomputable def ZengInterior.dropPrefix {k q m : ℕ} (h : q + m ≤ k)
    (I : Fin k ↪o ℕ) : Fin m ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun i : Fin m => I ⟨q + i.val, by omega⟩) (by
    intro i j hij
    apply I.strictMono
    change q + i.val < q + j.val
    exact Nat.add_lt_add_left hij q)

theorem ZengInterior.commonLength_le {k : ℕ} (I J : Fin k ↪o ℕ) (s : ℕ) :
    ZengInterior.commonInitialLength I J s ≤ k := by
  classical
  unfold ZengInterior.commonInitialLength
  exact Nat.find_min' _ (Or.inl rfl)

theorem ZengInterior.commonLength_pos {k : ℕ} (I J : Fin (k + 1) ↪o ℕ)
    (h : I 0 = J 0) : 0 < ZengInterior.commonInitialLength I J (I 0) := by
  classical
  by_contra! hz
  have hstop : let q := ZengInterior.commonInitialLength I J (I 0)
      q = k + 1 ∨ ∃ i : Fin (k + 1),
        i.val = q ∧ (I i ≠ I 0 + q ∨ J i ≠ I 0 + q) := by
    unfold ZengInterior.commonInitialLength
    exact @Nat.find_spec (fun q => q = k + 1 ∨ ∃ i : Fin (k + 1),
      i.val = q ∧ (I i ≠ I 0 + q ∨ J i ≠ I 0 + q))
      (fun _ => Classical.propDecidable _) ⟨k + 1, Or.inl rfl⟩
  dsimp only at hstop
  rw [Nat.eq_zero_of_le_zero hz] at hstop
  rcases hstop with he | ⟨i, hi, hg⟩
  · omega
  · have hi₀ : i = 0 := Fin.ext hi
    subst i
    simp [h] at hg

noncomputable def ZengInterior.peelFactorTerms (b : ℕ → ℝ) (interval : ℕ → ℕ → List ZengInterior.Contribution) {k : ℕ}
    (I J : Fin k ↪o ℕ) : List ZengInterior.Contribution :=
  match k, I, J with
  | 0, _, _ => [(0, 1)]
  | k + 1, I, J =>
    if hupper : I 0 < J 0 then
      if J 0 = I 0 + 1 then ZengInterior.peelFactorTerms b interval (ZengInterior.tailIndices I) (ZengInterior.tailIndices J)
      else []
    else if hlower : J 0 < I 0 then
      if I 0 = J 0 + 1 then ZengInterior.mulTerms [(1, b (I 0))]
        (ZengInterior.peelFactorTerms b interval (ZengInterior.tailIndices I) (ZengInterior.tailIndices J))
      else []
    else
      let q := ZengInterior.commonInitialLength I J (I 0)
      let m := k + 1 - q
      have hq : 0 < q := ZengInterior.commonLength_pos I J (by omega)
      have hle : q ≤ k + 1 := ZengInterior.commonLength_le I J (I 0)
      have hsplit : q + m ≤ k + 1 := by dsimp [m]; omega
      ZengInterior.mulTerms (interval (I 0) q)
        (ZengInterior.peelFactorTerms b interval (ZengInterior.dropPrefix hsplit I) (ZengInterior.dropPrefix hsplit J))
termination_by k
decreasing_by all_goals omega

noncomputable def ZengInterior.subtractIndices {k d : ℕ} (I : Fin k ↪o Fin d) (offset : ℕ)
    (h : ∀ i, offset ≤ (I i).val) : Fin k ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun i : Fin k => (I i).val - offset) (by
    intro i j hij
    have hlt : (I i).val < (I j).val := I.strictMono hij
    have hi := h i
    change (I i).val - offset < (I j).val - offset
    omega)

theorem ZengInterior.all_ge_head {d k : ℕ} (I : Fin (k + 1) ↪o Fin d) (i : Fin (k + 1)) :
    (I 0).val ≤ (I i).val :=
  I.monotone (Fin.zero_le i)

noncomputable def ZengInterior.borderedFactorTerms (b : ℕ → ℝ) (interval : ℕ → ℕ → List ZengInterior.Contribution)
    {M k : ℕ} (p : Fin M) (I J : Fin k ↪o Fin (M + 1)) : List ZengInterior.Contribution :=
  match k, I, J with
  | 0, _, _ => [(0, 1)]
  | k + 1, I, J =>
    let offset := M - (p.val + 1)
    if hi : (I 0).val < offset then
      if I 0 = J 0 then ZengInterior.borderedFactorTerms b interval p (ZengInterior.tailIndices I) (ZengInterior.tailIndices J)
      else []
    else if hj : (J 0).val < offset then []
    else if hitop : (I 0).val = offset then
      if hjtop : (J 0).val = offset then
        ZengInterior.peelFactorTerms b interval
          (ZengInterior.subtractIndices (ZengInterior.tailIndices I) (offset + 1) (by
            intro i
            have hlt : (I 0).val < (I i.succ).val := I.strictMono (Fin.succ_pos i)
            change offset + 1 ≤ (I i.succ).val
            omega))
          (ZengInterior.subtractIndices (ZengInterior.tailIndices J) offset (fun i =>
            hjtop ▸ ZengInterior.all_ge_head J i.succ))
      else []
    else
      ZengInterior.peelFactorTerms b interval
        (ZengInterior.subtractIndices I (offset + 1) (fun i => by have := ZengInterior.all_ge_head I i; omega))
        (ZengInterior.subtractIndices J offset (fun i => by have := ZengInterior.all_ge_head J i; omega))

noncomputable def ZengInterior.borderedTerms (θ : ℝ) (r : ℕ) {M k : ℕ} (p : Fin M)
    (I J : Fin k ↪o Fin (M + 1)) : List ZengInterior.Contribution :=
  ZengInterior.borderedFactorTerms (ZengInterior.tailRho θ r) (ZengInterior.intervalTerms θ r) p I J

/- Choose intermediate index sets along each chain and a common set of heights. -/
abbrev ZengInterior.MinorIndex (d k : ℕ) := {S : Finset (Fin d) // S.card = k}

noncomputable def ZengInterior.MinorIndex.embedding {d k : ℕ} (S : ZengInterior.MinorIndex d k) : Fin k ↪o Fin d :=
  S.val.orderEmbOfFin S.property

noncomputable def ZengInterior.prodTerms (xs : List (List ZengInterior.Contribution)) : List ZengInterior.Contribution :=
  xs.foldr ZengInterior.mulTerms [(0, 1)]

noncomputable def ZengInterior.chainTerms (θ : ℝ) (r : ℕ) {n k : ℕ}
    (I J : Fin k ↪o Fin (n + 2)) (chain : Fin n → ZengInterior.MinorIndex (n + 2) k) :
    List ZengInterior.Contribution :=
  ZengInterior.prodTerms (List.ofFn fun p : Fin (n + 1) =>
    ZengInterior.borderedTerms θ r p
      (Fin.cons (α := fun _ => Fin k ↪o Fin (n + 2)) I (fun q => ZengInterior.MinorIndex.embedding (chain q)) p)
      (Fin.snoc (α := fun _ => Fin k ↪o Fin (n + 2)) (fun q => ZengInterior.MinorIndex.embedding (chain q)) J p))

noncomputable def ZengInterior.outputTerms (θ : ℝ) (r : ℕ) {M k : ℕ}
    (I J : Fin k ↪o Fin (M + 1)) : List ZengInterior.Contribution :=
  match M, I, J with
  | 0, _, _ => [(0, 1)]
  | _n + 1, I, J => ZengInterior.sumTerms Finset.univ (ZengInterior.chainTerms θ r I J)

noncomputable def ZengInterior.indexBound {k : ℕ} (I : Fin k ↪o ℕ) : ℕ :=
  Finset.univ.sup I

theorem ZengInterior.le_indexBound {k : ℕ} (I : Fin k ↪o ℕ) (i : Fin k) :
    I i ≤ ZengInterior.indexBound I := Finset.le_sup (Finset.mem_univ i)

noncomputable def ZengInterior.boundedIndices {k M : ℕ} (I : Fin k ↪o ℕ) (h : ZengInterior.indexBound I ≤ M) :
    Fin k ↪o Fin (M + 1) :=
  OrderEmbedding.ofStrictMono
    (fun i : Fin k => ⟨I i, by have := (ZengInterior.le_indexBound I i).trans h; omega⟩)
    (fun _ _ hij => I.strictMono hij)

noncomputable def ZengInterior.heightContribution {M k : ℕ} (b : ℕ → ℝ) (K : ZengInterior.MinorIndex (M + 1) k) :
    ZengInterior.Contribution :=
  (∑ a : Fin k, (ZengInterior.MinorIndex.embedding K a).val,
    ∏ a : Fin k, ∏ h ∈ Finset.range (ZengInterior.MinorIndex.embedding K a).val, b (h + 1))

noncomputable def ZengInterior.hankelTerms (θ : ℝ) (r : ℕ) {k : ℕ} (I J : Fin k ↪o ℕ) : List ZengInterior.Contribution :=
  let M := max (ZengInterior.indexBound I) (ZengInterior.indexBound J)
  let I' := ZengInterior.boundedIndices I (le_max_left (ZengInterior.indexBound I) (ZengInterior.indexBound J))
  let J' := ZengInterior.boundedIndices J (le_max_right (ZengInterior.indexBound I) (ZengInterior.indexBound J))
  ZengInterior.sumTerms (Finset.univ.filter (fun K : ZengInterior.MinorIndex (M + 1) k =>
    ∀ a : Fin k, (ZengInterior.MinorIndex.embedding K a).val ≤ min (ZengInterior.indexBound I) (ZengInterior.indexBound J))) fun K =>
    ZengInterior.mulTerms (ZengInterior.mulTerms [ZengInterior.heightContribution (ZengInterior.tailRho θ r) K]
      (ZengInterior.outputTerms θ r I' (ZengInterior.MinorIndex.embedding K))) (ZengInterior.outputTerms θ r J' (ZengInterior.MinorIndex.embedding K))

noncomputable def ZengInterior.coefficientTerms (j : ℕ) (ts : List ZengInterior.Contribution) : ℝ :=
  (ts.map (fun t => if t.1 = j then t.2 else 0)).sum

def wishpool_target_prop : Prop :=
  ∀ (θ : ℝ), 0 ≤ θ → ∀ (r k : ℕ), 1 ≤ k → ∀ (I J : Fin k ↪o ℕ),
    let c := k.choose 2
    let D := ZengInterior.zengHankelMinor θ r I J
    let F := ZengInterior.normalizedHankelMinor θ r I J
    let ts := ZengInterior.hankelTerms θ r I J
    D = Polynomial.X ^ c * F ∧
      (∀ t ∈ ts, c ≤ t.1 ∧ 0 ≤ t.2) ∧
      (∀ d : ℕ, D.coeff d = ZengInterior.coefficientTerms d ts) ∧
      (∀ q : ℕ, F.coeff q = ZengInterior.coefficientTerms (q + c) ts)
