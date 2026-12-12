import Target

private theorem CubeInterval.free (j : Fin 4) (N : ℕ) :
    ProjectiveCubeFree (CubeIntervalExample j N) := by
  rintro ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz, hxyz⟩
  fin_cases j
  · simp [CubeIntervalExample, Finset.mem_Icc] at hx hy hz hxy hxz hyz hxyz
    rw [Nat.add_mod x y 3] at hxy
    rw [Nat.add_mod x z 3] at hxz
    rw [Nat.add_mod y z 3] at hyz
    rw [Nat.add_mod (x+y) z 3, Nat.add_mod x y 3] at hxyz
    omega
  · simp [CubeIntervalExample, Finset.mem_Icc] at hx hy hz hxyz
    omega
  · simp [CubeIntervalExample, Finset.mem_Icc] at hx hy hz hxy hxz hyz hxyz
    omega
  · simp [CubeIntervalExample, Finset.mem_Icc] at hx hy hz hxy hxz hyz hxyz
    omega

private theorem CubeInterval.cardMultiples (n q : ℕ) :
    ((Finset.Ioc 0 n).filter (fun x => q ∣ x)).card = n / q := by
  rw [← Nat.card_multiples' n q]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
  omega

private theorem CubeInterval.thirdRemainder (N : ℕ) :
    (CubeIntervalExample 0 N).card = N - N / 3 := by
  have eq : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  simp only [CubeIntervalExample, eq, ite_true]
  have partition := Finset.card_filter_add_card_filter_not
    (s := Finset.Ioc 0 N) (fun x => 3 ∣ x)
  rw [CubeInterval.cardMultiples, Nat.card_Ioc] at partition
  have complement : (Finset.Ioc 0 N).filter (fun x => ¬ 3 ∣ x) =
      (Finset.Ioc 0 N).filter (fun x => x % 3 ≠ 0) := by
    ext x
    simp only [Finset.mem_filter, Nat.dvd_iff_mod_eq_zero]
  rw [complement, Nat.sub_zero] at partition
  omega

private theorem CubeInterval.upperThird (N : ℕ) :
    (CubeIntervalExample 1 N).card = N - N / 3 := by
  have eq : CubeIntervalExample 1 N = Finset.Ioc (N / 3) N := by
    ext x
    simp [CubeIntervalExample, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [eq, Nat.card_Ioc]

private theorem CubeInterval.twoIntervals (N : ℕ) :
    (CubeIntervalExample 2 N).card = (2 * N / 9 - N / 9) + (N - 4 * N / 9) := by
  let low := Finset.Ioc (N / 9) (2 * N / 9)
  let high := Finset.Ioc (4 * N / 9) N
  have eq : CubeIntervalExample 2 N = low ∪ high := by
    ext x
    simp [CubeIntervalExample, low, high, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have disjoint : Disjoint low high := by
    refine Finset.disjoint_left.mpr ?_
    intro x hl hh
    simp only [low, high, Finset.mem_Ioc] at hl hh
    omega
  rw [eq, Finset.card_union_of_disjoint disjoint]
  simp only [low, high, Nat.card_Ioc]

private theorem CubeInterval.oddsAndUpperEvens (N : ℕ) :
    (CubeIntervalExample 3 N).card = N - N / 3 := by
  let selected : ℕ → Prop := fun x =>
    x % 2 = 1 ∨ (x % 2 = 0 ∧ 2 * N < 3 * x)
  have omitted :
      ((Finset.Icc 1 N).filter fun x => ¬ selected x) =
        (Finset.Ioc 0 (2 * N / 3)).filter (fun x => 2 ∣ x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc,
      selected, Nat.dvd_iff_mod_eq_zero]
    omega
  have partition := Finset.card_filter_add_card_filter_not
    (s := Finset.Icc 1 N) selected
  rw [omitted, CubeInterval.cardMultiples, Nat.card_Icc] at partition
  have eq : (CubeIntervalExample 3 N).card = ((Finset.Icc 1 N).filter selected).card := by
    simp [CubeIntervalExample, selected]
  omega

private theorem CubeInterval.divRatio (a b : ℕ) (hb : 0 < b) :
    Filter.Tendsto (fun n : ℕ => ((a * n / b : ℕ) : ℝ) / n)
      Filter.atTop (nhds ((a : ℝ) / b)) := by
  have error := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have lo : Filter.Tendsto (fun n : ℕ => (a : ℝ) / b - 1 / n)
      Filter.atTop (nhds ((a : ℝ) / b)) := by
    simpa using (tendsto_const_nhds.sub error)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have realN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have realB : (0 : ℝ) < b := by exact_mod_cast hb
    have euclidean := Nat.div_add_mod (a*n) b
    have remainder := Nat.mod_lt (a*n) hb
    have upper : a*n ≤ (a*n/b + 1)*b := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a*n/b) b]
      omega
    rw [sub_le_iff_le_add, ← add_div]
    apply (div_le_div_iff₀ realB realN).2
    exact_mod_cast upper
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have realN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have realB : (0 : ℝ) < b := by exact_mod_cast hb
    apply (div_le_div_iff₀ realN realB).2
    exact_mod_cast Nat.div_mul_le_self (a*n) b

private theorem CubeInterval.oneMinusThird :
    Filter.Tendsto (fun N : ℕ => ((N - N / 3 : ℕ) : ℝ) / N)
      Filter.atTop (nhds (2 / 3 : ℝ)) := by
  have ratio : Filter.Tendsto (fun N : ℕ => ((N / 3 : ℕ) : ℝ) / N)
      Filter.atTop (nhds (1 / 3 : ℝ)) := by
    simpa using CubeInterval.divRatio 1 3 (by decide)
  have limit : Filter.Tendsto (fun N : ℕ => 1 - ((N / 3 : ℕ) : ℝ) / N)
      Filter.atTop (nhds (2 / 3 : ℝ)) := by
    convert tendsto_const_nhds.sub ratio using 1
    norm_num
  refine limit.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  have nonzero : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [Nat.cast_sub (by omega : N / 3 ≤ N), sub_div, div_self nonzero]

private theorem CubeInterval.twoIntervalsLimit :
    Filter.Tendsto
      (fun N : ℕ => (((2 * N / 9 - N / 9) + (N - 4 * N / 9) : ℕ) : ℝ) / N)
      Filter.atTop (nhds (2 / 3 : ℝ)) := by
  have first : Filter.Tendsto (fun N : ℕ => ((N / 9 : ℕ) : ℝ) / N)
      Filter.atTop (nhds (1 / 9 : ℝ)) := by
    simpa using CubeInterval.divRatio 1 9 (by decide)
  have second : Filter.Tendsto (fun N : ℕ => ((2 * N / 9 : ℕ) : ℝ) / N)
      Filter.atTop (nhds (2 / 9 : ℝ)) := by
    simpa using CubeInterval.divRatio 2 9 (by decide)
  have fourth : Filter.Tendsto (fun N : ℕ => ((4 * N / 9 : ℕ) : ℝ) / N)
      Filter.atTop (nhds (4 / 9 : ℝ)) := by
    simpa using CubeInterval.divRatio 4 9 (by decide)
  have limit : Filter.Tendsto
      (fun N : ℕ => ((2 * N / 9 : ℕ) : ℝ) / N - ((N / 9 : ℕ) : ℝ) / N +
        (1 - ((4 * N / 9 : ℕ) : ℝ) / N))
      Filter.atTop (nhds (2 / 3 : ℝ)) := by
    convert (second.sub first).add (tendsto_const_nhds.sub fourth) using 1
    norm_num
  refine limit.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  have nonzero : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [Nat.cast_add, Nat.cast_sub (by omega : N / 9 ≤ 2*N / 9),
      Nat.cast_sub (by omega : 4*N / 9 ≤ N), add_div, sub_div, sub_div, div_self nonzero]

theorem wishpool_solution : wishpool_target_prop := by
  intro j
  refine ⟨CubeInterval.free j, ?_⟩
  fin_cases j
  · change Filter.Tendsto (fun N : ℕ => ((CubeIntervalExample 0 N).card : ℝ) / N) _ _
    simpa only [CubeInterval.thirdRemainder] using CubeInterval.oneMinusThird
  · change Filter.Tendsto (fun N : ℕ => ((CubeIntervalExample 1 N).card : ℝ) / N) _ _
    simpa only [CubeInterval.upperThird] using CubeInterval.oneMinusThird
  · change Filter.Tendsto (fun N : ℕ => ((CubeIntervalExample 2 N).card : ℝ) / N) _ _
    simpa only [CubeInterval.twoIntervals] using CubeInterval.twoIntervalsLimit
  · change Filter.Tendsto (fun N : ℕ => ((CubeIntervalExample 3 N).card : ℝ) / N) _ _
    simpa only [CubeInterval.oddsAndUpperEvens] using CubeInterval.oneMinusThird
