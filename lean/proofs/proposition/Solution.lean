import Target

theorem wishpool_solution : wishpool_target_prop := by
  intro t ht
  let k := soltesGeneratedK t
  change Fintype.card (BouquetVertex k (soltesGeneratedN t) (soltesGeneratedR t)) =
    6 * k^2 + 7 * k + 3
  have hs : 1 ≤ t^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 (Nat.ne_of_gt ht))
  have hCycle : soltesGeneratedN t - 1 = 6 * k + 5 := by
    dsimp [soltesGeneratedN, k, soltesGeneratedK]
    omega
  have hPendant : soltesGeneratedR t = 2 * k + 2 := by
    dsimp [soltesGeneratedR, k, soltesGeneratedK]
    omega
  simp only [BouquetVertex, Fintype.card_option, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, hCycle, hPendant]
  ring
