import Target

open scoped BigOperators

private theorem wick_choices_replicate {α : Type} (a : α) (n : ℕ) :
    shchukinVanLoockPairChoices (List.replicate n a) =
      List.replicate n (a, List.replicate (n - 1) a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change shchukinVanLoockPairChoices (a :: List.replicate (n + 1) a) = _
      rw [shchukinVanLoockPairChoices, ih]
      simp [List.replicate_succ]

private theorem wick_choices_blocks {α : Type} (a b : α) (n m : ℕ) :
    shchukinVanLoockPairChoices (List.replicate n a ++ List.replicate m b) =
      List.replicate n (a, List.replicate (n - 1) a ++ List.replicate m b) ++
      List.replicate m (b, List.replicate n a ++ List.replicate (m - 1) b) := by
  induction n with
  | zero => simp [wick_choices_replicate]
  | succ n ih =>
    cases n with
    | zero => simp [List.replicate_succ, shchukinVanLoockPairChoices, wick_choices_replicate]
    | succ n =>
      change shchukinVanLoockPairChoices (a :: (List.replicate (n + 1) a ++ List.replicate m b)) = _
      rw [shchukinVanLoockPairChoices, ih]
      simp [List.replicate_succ]

private theorem wick_fuel_ge {α : Type} (mean : α → ℂ) (cov : α → α → ℂ)
    (word : List α) (fuel fuel' : ℕ) (h : word.length ≤ fuel) (h' : word.length ≤ fuel') :
    shchukinVanLoockWick mean cov fuel word = shchukinVanLoockWick mean cov fuel' word := by
  have length_choices (w : List α) (a : α) (v : List α)
      (hmem : (a,v) ∈ shchukinVanLoockPairChoices w) : v.length + 1 = w.length := by
    induction w generalizing v with
    | nil => simp [shchukinVanLoockPairChoices] at hmem
    | cons x xs ih =>
      simp only [shchukinVanLoockPairChoices, List.mem_cons, List.mem_map] at hmem
      rcases hmem with hh | ⟨⟨y,ys⟩, hy, hh⟩
      · cases hh
        simp
      · cases hh
        have hh := ih _ hy
        simp only [List.length_cons]
        omega
  induction fuel generalizing word fuel' with
  | zero =>
    have hz : word = [] := List.length_eq_zero_iff.mp (by omega)
    subst word
    cases fuel' <;> rfl
  | succ fuel ih =>
    cases word with
    | nil => cases fuel' <;> rfl
    | cons x xs =>
      cases fuel' with
      | zero => simp at h'
      | succ fuel' =>
        simp only [shchukinVanLoockWick]
        have h₀ : xs.length ≤ fuel := by simp at h; omega
        have h₁ : xs.length ≤ fuel' := by simp at h'; omega
        rw [ih xs fuel' h₀ h₁]
        congr 2
        apply List.map_congr_left
        rintro ⟨y,ys⟩ hy
        simp only
        have he := length_choices xs y ys hy
        rw [ih ys fuel' (by omega) (by omega)]

private noncomputable def wickBlock {α : Type} (μ : α → ℂ) (σ : α → α → ℂ)
    (a b : α) (n m : ℕ) : ℂ :=
  shchukinVanLoockWick μ σ (n + m) (List.replicate n a ++ List.replicate m b)

private theorem wickBlock_succ {α : Type} (μ : α → ℂ) (σ : α → α → ℂ)
    (a b : α) (n m : ℕ) :
    wickBlock μ σ a b (n + 1) m =
      μ a * wickBlock μ σ a b n m +
      n * (σ a a * wickBlock μ σ a b (n - 1) m) +
      m * (σ a b * wickBlock μ σ a b n (m - 1)) := by
  unfold wickBlock
  rw [show n + 1 + m = n + m + 1 by omega, List.replicate_succ, List.cons_append,
    shchukinVanLoockWick, wick_choices_blocks]
  let left := List.replicate (n - 1) a ++ List.replicate m b
  let right := List.replicate n a ++ List.replicate (m - 1) b
  have hl : left.length = n - 1 + m := by simp [left]
  have hr : right.length = n + (m - 1) := by simp [right]
  have hleft := wick_fuel_ge μ σ left (n + m) (n - 1 + m) (by omega) (by omega)
  have hright := wick_fuel_ge μ σ right (n + m) (n + (m - 1)) (by omega) (by omega)
  simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  change (_ + (n * (σ a a * shchukinVanLoockWick μ σ (n + m) left) +
    m * (σ a b * shchukinVanLoockWick μ σ (n + m) right))) = _
  rw [hleft, hright, add_assoc]

private noncomputable def wickPure {α : Type} (μ : α → ℂ) (σ : α → α → ℂ)
    (a : α) (n : ℕ) : ℂ := shchukinVanLoockWick μ σ n (List.replicate n a)

private theorem wickPure_zero {α : Type} (μ : α → ℂ) (σ : α → α → ℂ) (a : α) :
    wickPure μ σ a 0 = 1 := rfl

private theorem wickPure_succ {α : Type} (μ : α → ℂ) (σ : α → α → ℂ) (a : α) (n : ℕ) :
    wickPure μ σ a (n + 1) = μ a * wickPure μ σ a n +
      n * (σ a a * wickPure μ σ a (n - 1)) := by
  simpa [wickBlock, wickPure] using wickBlock_succ μ σ a a n 0

private noncomputable def wickSum (A B : ℕ → ℂ) (c : ℂ) (n m : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) *
    ((m.descFactorial k : ℂ) * c ^ k * A (n - k) * B (m - k))

private theorem wickSum_zero {A B : ℕ → ℂ} {c : ℂ} (h : A 0 = 1) (m : ℕ) :
    wickSum A B c 0 m = B m := by simp [wickSum, h]

private theorem wickSum_succ (A B : ℕ → ℂ) (u v c : ℂ)
    (hA : ∀ n : ℕ, A (n + 1) = u * A n + n * (v * A (n - 1))) (n m : ℕ) :
    wickSum A B c (n + 1) m = u * wickSum A B c n m +
      n * (v * wickSum A B c (n - 1) m) + m * (c * wickSum A B c n (m - 1)) := by
  classical
  unfold wickSum
  rw [Finset.sum_choose_succ_mul (fun k l => (m.descFactorial k : ℂ) * c ^ k * A l * B (m - k)) n]
  have hleft : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) *
      ((m.descFactorial k : ℂ) * c ^ k * A (n + 1 - k) * B (m - k))) =
      u * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) *
        ((m.descFactorial k : ℂ) * c ^ k * A (n - k) * B (m - k))) +
      (v * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (n - k : ℕ) *
        ((m.descFactorial k : ℂ) * c ^ k * A (n - 1 - k) * B (m - k)))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [show n + 1 - k = n - k + 1 by omega, hA, show n - k - 1 = n - 1 - k by omega]
    ring
  have hmid : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (n - k : ℕ) *
        ((m.descFactorial k : ℂ) * c ^ k * A (n - 1 - k) * B (m - k))) =
      n * (∑ k ∈ Finset.range (n - 1 + 1), ((n - 1).choose k : ℂ) *
        ((m.descFactorial k : ℂ) * c ^ k * A (n - 1 - k) * B (m - k))) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have he := congrArg (fun j : ℕ => (j : ℂ)) (Nat.choose_mul_succ_eq n k)
      push_cast at he
      rw [← he]
      push_cast
      ring
  have hright : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) *
      ((m.descFactorial (k + 1) : ℂ) * c ^ (k + 1) * A (n - k) * B (m - (k + 1)))) =
      m * (c * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) *
        (((m - 1).descFactorial k : ℂ) * c ^ k * A (n - k) * B (m - 1 - k)))) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have he : m.descFactorial (k + 1) = m * (m - 1).descFactorial k := by
      cases m with
      | zero => simp [Nat.descFactorial_succ]
      | succ m => rw [Nat.succ_descFactorial_succ]; rfl
    rw [he, Nat.cast_mul, pow_succ, show m - (k + 1) = m - 1 - k by omega]
    ring
  rw [hleft, hmid, hright]
  ring

private theorem wickBlock_eq_sum {α : Type} (μ : α → ℂ) (σ : α → α → ℂ) (a b : α)
    (n m : ℕ) : wickBlock μ σ a b n m =
      wickSum (wickPure μ σ a) (wickPure μ σ b) (σ a b) n m := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    cases n with
    | zero =>
      rw [wickSum_zero (wickPure_zero μ σ a)]
      simp [wickBlock, wickPure]
    | succ n =>
      rw [wickBlock_succ, wickSum_succ _ _ _ _ _ (wickPure_succ μ σ a)]
      rw [ih n (by omega) m, ih (n - 1) (by omega) m, ih n (by omega) (m - 1)]

private abbrev eprVector := Fin 4 → ℂ
private abbrev eprMatrix := Matrix (Fin 4) (Fin 4) ℝ

private noncomputable def eprForm (M : eprMatrix) (u v : eprVector) : ℂ :=
  ∑ i : Fin 4, ∑ j : Fin 4, u i * shchukinVanLoockOrderedCovariance M i j * v j

private noncomputable def eprMean (m : Fin 4 → ℝ) (u : eprVector) : ℂ :=
  ∑ i : Fin 4, u i * Complex.ofReal (m i)

private def eprAdj (u : eprVector) : eprVector := fun i => star (u i)

private theorem eprAdj_adj (u : eprVector) : eprAdj (eprAdj u) = u := by ext i; simp [eprAdj]

private theorem eprMean_adj (m : Fin 4 → ℝ) (u : eprVector) :
    eprMean m (eprAdj u) = star (eprMean m u) := by
  simp [eprMean, eprAdj]

private theorem eprOmega_skew (i j : Fin 4) :
    shchukinVanLoockOmega j i = -shchukinVanLoockOmega i j := by
  fin_cases i <;> fin_cases j <;> norm_num [shchukinVanLoockOmega]

private theorem eprCov_adj (M : eprMatrix) (hM : ∀ i j, M i j = M j i) (i j : Fin 4) :
    star (shchukinVanLoockOrderedCovariance M i j) = shchukinVanLoockOrderedCovariance M j i := by
  simp [shchukinVanLoockOrderedCovariance, hM i j, eprOmega_skew i j]

private theorem eprForm_adj (M : eprMatrix) (hM : ∀ i j, M i j = M j i) (u v : eprVector) :
    star (eprForm M u v) = eprForm M (eprAdj v) (eprAdj u) := by
  simp only [eprForm, Complex.star_def, map_sum, map_mul]
  simp only [← Complex.star_def, eprCov_adj M hM, eprAdj]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem eprForm_commutator (M : eprMatrix) (hM : ∀ i j, M i j = M j i) (u v : eprVector) :
    eprForm M u v - eprForm M v u =
      Complex.I * (u 0 * v 2 + u 1 * v 3 - u 2 * v 0 - u 3 * v 1) := by
  unfold eprForm
  have hreorder : (∑ i : Fin 4, ∑ j : Fin 4, v i * shchukinVanLoockOrderedCovariance M i j * u j) =
      ∑ i : Fin 4, ∑ j : Fin 4, u i * shchukinVanLoockOrderedCovariance M j i * v j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hreorder, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, shchukinVanLoockOrderedCovariance]
  have hdiff (i j : Fin 4) :
      u i * ((M i j : ℂ) + Complex.I * (shchukinVanLoockOmega i j : ℂ) / 2) * v j -
      u i * ((M j i : ℂ) + Complex.I * (shchukinVanLoockOmega j i : ℂ) / 2) * v j =
      Complex.I * (u i * (shchukinVanLoockOmega i j : ℂ) * v j) := by
    rw [← hM i j, eprOmega_skew i j, Complex.ofReal_neg]
    ring
  simp_rw [hdiff, ← Finset.mul_sum]
  norm_num [Fin.sum_univ_succ, shchukinVanLoockOmega]
  ring

private theorem eprForm_linear (M : eprMatrix) (u v a b : eprVector) (x : ℂ) :
    eprForm M (fun i => x * u i + v i) (fun i => a i + b i) =
      x * eprForm M u a + x * eprForm M u b + eprForm M v a + eprForm M v b := by
  simp only [eprForm, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem eprForm_gram (M : eprMatrix) (u v : eprVector) (z : ℂ) :
    eprForm M (eprAdj (fun i => z * u i + v i)) (fun i => z * u i + v i) =
      (Complex.normSq z : ℂ) * eprForm M (eprAdj u) u +
        star z * eprForm M (eprAdj u) v + z * eprForm M (eprAdj v) u +
        eprForm M (eprAdj v) v := by
  have h : star z * z = (Complex.normSq z : ℂ) := by
    rw [mul_comm]
    exact Complex.mul_conj z
  rw [← h]
  simp only [eprAdj, star_add, star_mul, eprForm, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem real_diag_form (M : eprMatrix) (hM : ∀ i j, M i j = M j i) (v : eprVector) :
    (eprForm M (eprAdj v) v).im = 0 := by
  have h := congrArg Complex.im (eprForm_adj M hM (eprAdj v) v)
  simp only [eprAdj_adj, Complex.star_def, Complex.conj_im] at h
  linarith

private theorem quadratic_gram_det (a b : ℝ) (c : ℂ) (ha : 0 ≤ a)
    (h : ∀ t u : ℝ, 0 ≤ a * (t ^ 2 + u ^ 2) + 2 * (t * c.re + u * c.im) + b) :
    Complex.normSq c ≤ a * b := by
  by_cases haz : a = 0
  · subst a
    by_cases hz : Complex.normSq c = 0
    · simp [hz]
    have hc : 0 < c.re ^ 2 + c.im ^ 2 := by
      simpa [Complex.normSq_apply, pow_two] using lt_of_le_of_ne (Complex.normSq_nonneg c) (Ne.symm hz)
    let d := c.re ^ 2 + c.im ^ 2
    have hd : d ≠ 0 := hc.ne'
    have hp := h (-(b + 1) * c.re / (2 * d)) (-(b + 1) * c.im / (2 * d))
    have he : 2 * (-(b + 1) * c.re / (2 * d) * c.re +
        -(b + 1) * c.im / (2 * d) * c.im) + b = -1 := by
      field_simp
      dsimp [d]
      ring
    rw [zero_mul, zero_add, he] at hp
    linarith
  · have hp := h (-c.re / a) (-c.im / a)
    have he : a * ((-c.re / a) ^ 2 + (-c.im / a) ^ 2) +
        2 * (-c.re / a * c.re + -c.im / a * c.im) + b =
        (a * b - Complex.normSq c) / a := by
      field_simp
      simp only [Complex.normSq_apply]
      ring
    rw [he] at hp
    have hmul := mul_nonneg hp ha
    rw [div_mul_cancel₀ _ haz] at hmul
    exact sub_nonneg.mp hmul

private theorem eprForm_gram_det (M : eprMatrix) (hM : shchukinVanLoockPhysical M) (u v : eprVector) :
    Complex.normSq (eprForm M (eprAdj u) v) ≤
      (eprForm M (eprAdj u) u).re * (eprForm M (eprAdj v) v).re := by
  have hNonneg : 0 ≤ (eprForm M (eprAdj u) u).re := hM.2 u
  apply quadratic_gram_det _ _ _ hNonneg
  intro t w
  let z : ℂ := ⟨t,w⟩
  have h := hM.2 (fun i => z * u i + v i)
  change 0 ≤ (eprForm M (eprAdj (fun i => z * u i + v i)) (fun i => z * u i + v i)).re at h
  rw [eprForm_gram] at h
  have hc := eprForm_adj M hM.1 (eprAdj u) v
  rw [eprAdj_adj] at hc
  rw [← hc] at h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply, z, pow_two] at h ⊢
  nlinarith

private noncomputable def eprA : eprVector := shchukinVanLoockMode 0 2 Complex.I
private noncomputable def eprB : eprVector := shchukinVanLoockMode 1 3 Complex.I

private theorem eprAdj_mode (q p : Fin 4) (phase : ℂ) :
    eprAdj (shchukinVanLoockMode q p phase) = shchukinVanLoockMode q p (star phase) := by
  ext i
  by_cases hq : i = q
  · simp [eprAdj, shchukinVanLoockMode, hq]
  · by_cases hp : i = p
    · have hpq : p ≠ q := hp ▸ hq
      simp [eprAdj, shchukinVanLoockMode, hp, hpq]
    · simp [eprAdj, shchukinVanLoockMode, hq, hp]

private theorem eprRoot_sq : (Complex.ofReal (Real.sqrt 2)) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem eprForm_A_adj_diff (M : eprMatrix) (hM : ∀ i j, M i j = M j i) :
    eprForm M eprA (eprAdj eprA) - eprForm M (eprAdj eprA) eprA = 1 := by
  rw [eprForm_commutator M hM]
  simp only [eprA, eprAdj_mode, Complex.star_def, Complex.conj_I]
  norm_num [shchukinVanLoockMode]
  have hroot : Complex.ofReal (Real.sqrt 2) ≠ 0 := by
    intro hz
    have h := eprRoot_sq
    rw [hz] at h
    norm_num at h
  field_simp
  rw [eprRoot_sq]
  norm_num [pow_two, Complex.I_mul_I]

private theorem eprForm_B_adj_diff (M : eprMatrix) (hM : ∀ i j, M i j = M j i) :
    eprForm M eprB (eprAdj eprB) - eprForm M (eprAdj eprB) eprB = 1 := by
  rw [eprForm_commutator M hM]
  simp only [eprB, eprAdj_mode, Complex.star_def, Complex.conj_I]
  norm_num [shchukinVanLoockMode]
  have hroot : Complex.ofReal (Real.sqrt 2) ≠ 0 := by
    intro hz
    have h := eprRoot_sq
    rw [hz] at h
    norm_num at h
  field_simp
  rw [eprRoot_sq]
  norm_num [pow_two, Complex.I_mul_I]

private theorem eprForm_ab (M : eprMatrix) (hM : ∀ i j, M i j = M j i) :
    eprForm M eprA eprB = eprForm M eprB eprA := by
  apply sub_eq_zero.mp
  rw [eprForm_commutator M hM]
  norm_num [eprA, eprB, shchukinVanLoockMode]

private theorem wickPure_adj (M : eprMatrix) (hM : ∀ i j, M i j = M j i)
    (m : Fin 4 → ℝ) (u : eprVector) (n : ℕ) :
    wickPure (eprMean m) (eprForm M) (eprAdj u) n = star (wickPure (eprMean m) (eprForm M) u n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp only [wickPure_zero, star_one]
    | succ n =>
      rw [wickPure_succ, wickPure_succ, ih n (by omega), ih (n - 1) (by omega), eprMean_adj,
        ← eprForm_adj M hM u u]
      simp

private theorem eprMoment_block (M : eprMatrix) (m : Fin 4 → ℝ) (u v : eprVector) (n : ℕ) :
    shchukinVanLoockMoment m M (List.replicate n u ++ List.replicate n v) =
    wickSum (wickPure (eprMean m) (eprForm M) u) (wickPure (eprMean m) (eprForm M) v)
      (eprForm M u v) n n := by
  unfold shchukinVanLoockMoment
  simp only [List.length_append, List.length_replicate]
  exact wickBlock_eq_sum (eprMean m) (eprForm M) u v n n

private theorem epr_sum_term (a b s : ℝ) (c x y : ℂ) (k : ℕ) :
    (((a : ℂ) ^ k * star x * x) + (s : ℂ) * ((star c) ^ k * star x * star y + c ^ k * y * x) +
      (b : ℂ) ^ k * y * star y).re =
    a ^ k * Complex.normSq x + b ^ k * Complex.normSq y + 2 * s * (c ^ k * x * y).re := by
  have ha : (a : ℂ) ^ k * star x * x = Complex.ofReal (a ^ k * Complex.normSq x) := by
    rw [mul_assoc, mul_comm (star x), Complex.star_def, Complex.mul_conj, Complex.ofReal_mul, Complex.ofReal_pow]
  have hb : (b : ℂ) ^ k * y * star y = Complex.ofReal (b ^ k * Complex.normSq y) := by
    rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.ofReal_mul, Complex.ofReal_pow]
  have hc : (star c) ^ k * star x * star y = star (c ^ k * y * x) := by
    simp only [Complex.star_def, map_pow, map_mul]
    ring
  rw [ha, hb, hc, show c ^ k * x * y = c ^ k * y * x by ring]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.star_def, Complex.conj_re]
  ring

private theorem epr_sum_rewrite (a b s : ℝ) (c : ℂ) (X Y : ℕ → ℂ) (n : ℕ) :
    (wickSum (fun l => star (X l)) X (a : ℂ) n n + (s : ℂ) *
      (wickSum (fun l => star (X l)) (fun l => star (Y l)) (star c) n n + wickSum Y X c n n) +
      wickSum Y (fun l => star (Y l)) (b : ℂ) n n).re =
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (n.descFactorial k : ℝ) *
      (a ^ k * Complex.normSq (X (n - k)) + b ^ k * Complex.normSq (Y (n - k)) +
        2 * s * (c ^ k * X (n - k) * Y (n - k)).re) := by
  unfold wickSum
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [show ((n.choose k : ℂ) * ((n.descFactorial k : ℂ) * (a : ℂ) ^ k * star (X (n - k)) * X (n - k)) +
      (s : ℂ) * ((n.choose k : ℂ) * ((n.descFactorial k : ℂ) * (star c) ^ k * star (X (n - k)) * star (Y (n - k))) +
        (n.choose k : ℂ) * ((n.descFactorial k : ℂ) * c ^ k * Y (n - k) * X (n - k))) +
      (n.choose k : ℂ) * ((n.descFactorial k : ℂ) * (b : ℂ) ^ k * Y (n - k) * star (Y (n - k)))) =
      Complex.ofReal ((n.choose k : ℝ) * (n.descFactorial k : ℝ)) *
      ((a : ℂ) ^ k * star (X (n - k)) * X (n - k) + (s : ℂ) *
        ((star c) ^ k * star (X (n - k)) * star (Y (n - k)) + c ^ k * Y (n - k) * X (n - k)) +
        (b : ℂ) ^ k * Y (n - k) * star (Y (n - k))) by push_cast; ring]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, epr_sum_term]

open Set

private theorem two_sum_convex {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f)
    {lo hi x y : ℝ} (hlo : 0 ≤ lo) (hhi : lo ≤ hi) (hx : lo ≤ x) (hx' : x ≤ hi)
    (hs : x + y = lo + hi) : f x + f y ≤ f lo + f hi := by
  by_cases heq : lo = hi
  · have hx0 : x = lo := by linarith
    have hy0 : y = lo := by linarith
    simp [← heq, hx0, hy0]
  have hpos : 0 < hi - lo := sub_pos.mpr (lt_of_le_of_ne hhi heq)
  let c := (x - lo) / (hi - lo)
  have hc : 0 ≤ c := div_nonneg (by linarith) hpos.le
  have hc' : c ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
  have hlin : c * (hi - lo) = x - lo := div_mul_cancel₀ _ hpos.ne'
  have hmix : (1 - c) * lo + c * hi = x := by nlinarith [hlin]
  have hmix' : c * lo + (1 - c) * hi = y := by nlinarith [hlin]
  have h1 := hf.2 (show lo ∈ Ici 0 from hlo) (show hi ∈ Ici 0 from hlo.trans hhi)
    (sub_nonneg.mpr hc') hc (show (1 - c) + c = 1 by ring)
  have h2 := hf.2 (show lo ∈ Ici 0 from hlo) (show hi ∈ Ici 0 from hlo.trans hhi)
    hc (sub_nonneg.mpr hc') (show c + (1 - c) = 1 by ring)
  simp only [smul_eq_mul, hmix] at h1
  simp only [smul_eq_mul, hmix'] at h2
  linarith

private theorem highest_pairing_bound (a b z : ℝ) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (h₂ : z ≤ (a + 1) * b) (q : ℝ) (hq : 1 ≤ q) :
    1 ≤ (a ^ 2 : ℝ) ^ q + ((b + 1) ^ 2 : ℝ) ^ q - 2 * z ^ q := by
  let f := fun t : ℝ => t ^ q
  have hf : ConvexOn ℝ (Ici 0) f := convexOn_rpow hq
  have hmon : MonotoneOn f (Ici 0) := Real.monotoneOn_rpow_Ici_of_exponent_nonneg (by linarith)
  let x := min (a ^ 2) ((b + 1) ^ 2)
  let y := max (a ^ 2) ((b + 1) ^ 2)
  have hx : 0 ≤ x := le_min (sq_nonneg _) (sq_nonneg _)
  have hy : 0 ≤ y := (sq_nonneg a).trans (le_max_left _ _)
  have hsqsum : x + y = a ^ 2 + (b + 1) ^ 2 := min_add_max _ _
  have hfsum : f x + f y = f (a ^ 2) + f ((b + 1) ^ 2) := by
    rcases le_total (a ^ 2) ((b + 1) ^ 2) with h | h
    · simp [x, y, min_eq_left h, max_eq_right h]
    · simp [x, y, min_eq_right h, max_eq_left h, add_comm]
  have htotal : (z + 1) + z ≤ x + y := by
    rw [hsqsum]
    nlinarith [sq_nonneg (a - b)]
  have htop : z + 1 ≤ y := by
    rcases le_total a (b + 1) with h | h
    · have hh : z + 1 ≤ (b + 1) ^ 2 := by nlinarith [mul_nonneg hb (sub_nonneg.mpr h)]
      exact hh.trans (le_max_right _ _)
    · have hh : z + 1 ≤ a ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ a + 1 by linarith) (sub_nonneg.mpr h)]
      exact hh.trans (le_max_left _ _)
  have hsum : f z + f (z + 1) ≤ f x + f y := by
    by_cases hxz : z ≤ x
    · exact add_le_add (hmon hz hx hxz) (hmon (show z + 1 ∈ Ici 0 from by change 0 ≤ z + 1; linarith) hy htop)
    · have hcomp := two_sum_convex hf hx (show x ≤ y by exact min_le_max)
        (show x ≤ z by linarith) (show z ≤ y by linarith) (show z + (x + y - z) = x + y by ring)
      have hcomp' := hmon (show 0 ≤ z + 1 by linarith) (show 0 ≤ x + y - z by linarith)
        (show z + 1 ≤ x + y - z by linarith)
      linarith
  have hstep := two_sum_convex hf (show (0 : ℝ) ≤ 0 by norm_num) (show 0 ≤ z + 1 by linarith)
    hz (show z ≤ z + 1 by linarith) (show z + 1 = 0 + (z + 1) by ring)
  change f z + f 1 ≤ f 0 + f (z + 1) at hstep
  have h0 : f 0 = 0 := Real.zero_rpow (by linarith)
  have hOne : f 1 = 1 := Real.one_rpow q
  change 1 ≤ f (a ^ 2) + f ((b + 1) ^ 2) - 2 * f z
  linarith

private theorem normSq_power (z : ℂ) (k : ℕ) : Complex.normSq (z ^ k) = Complex.normSq z ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Complex.normSq_mul, ih, pow_succ]

private theorem gram_power_term_nonneg (a b : ℝ) (c x y : ℂ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : Complex.normSq c ≤ a * b) (s : ℝ) (hs : s = 1 ∨ s = -1) (k : ℕ) :
    0 ≤ a ^ k * Complex.normSq x + b ^ k * Complex.normSq y +
      2 * s * (c ^ k * x * y).re := by
  let X := a ^ k * Complex.normSq x
  let Y := b ^ k * Complex.normSq y
  let Z := c ^ k * x * y
  have hX : 0 ≤ X := mul_nonneg (pow_nonneg ha _) (Complex.normSq_nonneg _)
  have hY : 0 ≤ Y := mul_nonneg (pow_nonneg hb _) (Complex.normSq_nonneg _)
  have hC := pow_le_pow_left₀ (Complex.normSq_nonneg c) hc k
  have hsq : Z.re ^ 2 ≤ X * Y := by
    calc
      Z.re ^ 2 ≤ Complex.normSq Z := by simpa [pow_two] using Complex.re_sq_le_normSq Z
      _ = Complex.normSq c ^ k * (Complex.normSq x * Complex.normSq y) := by
        simp only [Z, Complex.normSq_mul, normSq_power]
        ring
      _ ≤ (a * b) ^ k * (Complex.normSq x * Complex.normSq y) :=
        mul_le_mul_of_nonneg_right hC (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      _ = X * Y := by simp only [X, Y, mul_pow]; ring
  have hbound : |Z.re| ≤ (X + Y) / 2 :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (X - Y)]) (by linarith)
  have hLow := (abs_le.mp hbound).1
  have hHigh := (abs_le.mp hbound).2
  change 0 ≤ X + Y + 2 * s * Z.re
  rcases hs with rfl | rfl <;> linarith

private theorem epr_sq_rpow (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    (a ^ 2 : ℝ) ^ ((n : ℝ) / 2) = a ^ n := by
  rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha, ← Real.rpow_natCast a n]
  congr 1
  push_cast
  ring

private theorem epr_final_term (a b s : ℝ) (c : ℂ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : s = 1 ∨ s = -1) (hc : Complex.normSq c ≤ (a + 1) * b) (n : ℕ) (hn : 2 ≤ n) :
    1 ≤ a ^ n + (b + 1) ^ n + 2 * s * (c ^ n).re := by
  let q := (n : ℝ) / 2
  have hq : 1 ≤ q := by
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [q]
    linarith
  have hz := Complex.normSq_nonneg c
  have hbound := highest_pairing_bound a b (Complex.normSq c) hb hz hc q hq
  change 1 ≤ (a ^ 2 : ℝ) ^ ((n : ℝ) / 2) + ((b + 1) ^ 2 : ℝ) ^ ((n : ℝ) / 2) -
    2 * Complex.normSq c ^ q at hbound
  rw [epr_sq_rpow a ha n, epr_sq_rpow (b + 1) (by linarith) n] at hbound
  have hpow : (Complex.normSq c ^ q) ^ 2 = Complex.normSq c ^ n := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hz, ← Real.rpow_natCast _ n]
    congr 1
    dsimp [q]
    ring
  have hre := Complex.re_sq_le_normSq (c ^ n)
  rw [normSq_power] at hre
  have habs : |(c ^ n).re| ≤ Complex.normSq c ^ q :=
    abs_le_of_sq_le_sq (by rw [hpow, pow_two]; exact hre) (Real.rpow_nonneg hz _)
  have hpair := abs_le.mp habs
  rcases hs with rfl | rfl <;> linarith [hpair.1, hpair.2]

private theorem epr_sum_ge_factorial (a b s : ℝ) (c : ℂ) (X Y : ℕ → ℂ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : s = 1 ∨ s = -1)
    (h₁ : Complex.normSq c ≤ a * (b + 1)) (h₂ : Complex.normSq c ≤ (a + 1) * b)
    (hX : X 0 = 1) (hY : Y 0 = 1) (n : ℕ) (hn : 2 ≤ n) :
    (n.factorial : ℝ) ≤
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (n.descFactorial k : ℝ) *
      (a ^ k * Complex.normSq (X (n - k)) + (b + 1) ^ k * Complex.normSq (Y (n - k)) +
        2 * s * (c ^ k * X (n - k) * Y (n - k)).re) := by
  rw [Finset.sum_range_succ]
  have first : 0 ≤ (∑ k ∈ Finset.range n, (n.choose k : ℝ) * (n.descFactorial k : ℝ) *
      (a ^ k * Complex.normSq (X (n - k)) + (b + 1) ^ k * Complex.normSq (Y (n - k)) +
        2 * s * (c ^ k * X (n - k) * Y (n - k)).re)) := by
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (gram_power_term_nonneg a (b + 1) c _ _ ha (by linarith) h₁ s hs k)
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.descFactorial_self, Nat.sub_self,
    hX, hY, map_one, mul_one]
  have h := mul_le_mul_of_nonneg_left (epr_final_term a b s c ha hb hs h₂ n hn) (Nat.cast_nonneg n.factorial)
  linarith

theorem wishpool_solution : wishpool_target_prop := by
  intro m M physical n hn s hs
  let ad := eprAdj eprA
  let bd := eprAdj eprB
  let A := (eprForm M ad eprA).re
  let B := (eprForm M bd eprB).re
  let C := eprForm M eprB eprA
  let X := wickPure (eprMean m) (eprForm M) eprA
  let Y := wickPure (eprMean m) (eprForm M) eprB
  have ha : 0 ≤ A := physical.2 eprA
  have hb : 0 ≤ B := physical.2 eprB
  have hA : eprForm M ad eprA = (A : ℂ) := by
    refine Complex.ext rfl ?_
    exact real_diag_form M physical.1 eprA
  have hB : eprForm M bd eprB = (B : ℂ) := by
    refine Complex.ext rfl ?_
    exact real_diag_form M physical.1 eprB
  have hAA : eprForm M eprA ad = (A + 1 : ℝ) := by
    have h := eprForm_A_adj_diff M physical.1
    change eprForm M eprA ad - eprForm M ad eprA = 1 at h
    rw [hA] at h
    push_cast
    exact eq_add_of_sub_eq h |>.trans (add_comm _ _)
  have hBB : eprForm M eprB bd = (B + 1 : ℝ) := by
    have h := eprForm_B_adj_diff M physical.1
    change eprForm M eprB bd - eprForm M bd eprB = 1 at h
    rw [hB] at h
    push_cast
    exact eq_add_of_sub_eq h |>.trans (add_comm _ _)
  have hC : eprForm M ad bd = star C := (eprForm_adj M physical.1 eprB eprA).symm
  have h₁ : Complex.normSq C ≤ A * (B + 1) := by
    have h := eprForm_gram_det M physical eprA bd
    rw [show eprAdj bd = eprB from eprAdj_adj eprB, hA, hBB, hC, Complex.star_def, Complex.normSq_conj] at h
    simpa using h
  have h₂ : Complex.normSq C ≤ (A + 1) * B := by
    have h := eprForm_gram_det M physical ad eprB
    rw [show eprAdj ad = eprA from eprAdj_adj eprA, hAA, hB, eprForm_ab M physical.1] at h
    simpa using h
  have haAdj : shchukinVanLoockMode 0 2 (-Complex.I) = ad := by
    simp [ad, eprA, eprAdj_mode]
  have hbAdj : shchukinVanLoockMode 1 3 (-Complex.I) = bd := by
    simp [bd, eprB, eprAdj_mode]
  have hxAdj : wickPure (eprMean m) (eprForm M) ad = fun l => star (X l) :=
    funext (wickPure_adj M physical.1 m eprA)
  have hyAdj : wickPure (eprMean m) (eprForm M) bd = fun l => star (Y l) :=
    funext (wickPure_adj M physical.1 m eprB)
  unfold shchukinVanLoockFactorialMoment
  simp only [haAdj, hbAdj, eprMoment_block, show shchukinVanLoockMode 0 2 Complex.I = eprA from rfl,
    show shchukinVanLoockMode 1 3 Complex.I = eprB from rfl, hxAdj, hyAdj]
  change (n.factorial : ℝ) ≤ (wickSum (fun l => star (X l)) X (eprForm M ad eprA) n n + (s : ℂ) *
    (wickSum (fun l => star (X l)) (fun l => star (Y l)) (eprForm M ad bd) n n +
      wickSum Y X C n n) + wickSum Y (fun l => star (Y l)) (eprForm M eprB bd) n n).re
  rw [hA, hBB, hC, epr_sum_rewrite]
  exact epr_sum_ge_factorial A B s C X Y ha hb hs h₁ h₂ rfl rfl n (by omega)
