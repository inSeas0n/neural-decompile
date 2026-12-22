import NeuralDecompileCert

-- Negative control 08: Degenerate `l_rt = mu_rt = 2` collapses Heavy-Ball strict acceleration.
example :
    ((2 - 2 : Int) * (2 * 2 + 2 * 2)) * ((2 - 2 : Int) * (2 * 2 + 2 * 2)) <
    ((2 + 2 : Int) * (2 * 2 - 2 * 2)) * ((2 + 2 : Int) * (2 * 2 - 2 * 2)) := by
  decide
