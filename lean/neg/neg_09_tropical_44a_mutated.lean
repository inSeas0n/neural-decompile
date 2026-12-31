import NeuralDecompileCert

open NeuralDecompileCert.TropicalMicroscope

-- Negative control 09: Mutated -1 ULP on Target 4.4a (`decompiledTarget44a - 1`) fails on K_3 (`36 <= 27` is FALSE).
example :
    quadFormA graphK3 (fun _ => 1) * quadFormA graphK3 (fun _ => 1) ≤
    (decompiledTarget44a 6 2 4 4 4 4 4 4 - 1) *
      (sumSq 3 (fun _ => 1) * sumSq 3 (fun _ => 1)) := by
  decide
