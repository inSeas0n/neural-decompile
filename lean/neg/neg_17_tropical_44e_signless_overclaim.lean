import NeuralDecompileCert

open NeuralDecompileCert.TropicalMicroscope
open NeuralDecompileCert.TropicalMicroscopeV21

-- Negative control 17: Overclaiming Target 4.4e (`q2Bound - 1` on K_3, i.e., 4 - 1 = 3)
-- violates the Signless Laplacian Rayleigh bound `quadFormQ2 = 24 <= 18 = 2 * 3 * ||x||^2` (FALSE).
example :
    quadFormQ2 graphK3 (fun _ => 1) ≤
    2 * (q2Bound graphK3 - 1) * sumSq 3 (fun _ => 1) := by
  decide
