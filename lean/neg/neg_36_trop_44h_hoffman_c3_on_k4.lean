-- Hard-Negative Control 4.4h-3: Claiming chi(K_4) <= 3 via normalized Hoffman bound p <= c * (p - q) must fail.
-- For K_4 with exact mu_max = 4/3 (p = 4, q = 3), Hoffman gives 4 <= c * (4 - 3) = c.
-- Claiming c = 3 satisfies 4 <= 3 * (4 - 3) is FALSE!
theorem neg_trop_p3_03_hoffman_c3_on_k4 : 4 ≤ 3 * (4 - 3) := by decide
