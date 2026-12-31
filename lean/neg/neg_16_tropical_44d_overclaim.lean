import NeuralDecompileCert

open NeuralDecompileCert.TropicalMicroscope
open NeuralDecompileCert.TropicalMicroscopeV21

-- Negative control 16: Overclaiming Target 4.4d (`rMaxBound - 1` on K_3, i.e., 4 - 1 = 3)
-- violates the Rayleigh inequality `(x^T A x)^2 = 36 <= 27 = 3 * ||x||^4` on K_3 (FALSE).
example :
    quadFormA graphK3 (fun _ => 1) * quadFormA graphK3 (fun _ => 1) ≤
    (decompiledTarget44d (rMaxBound graphK3) - 1) *
      (sumSq 3 (fun _ => 1) * sumSq 3 (fun _ => 1)) := by
  decide
