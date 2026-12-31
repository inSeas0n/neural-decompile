import NeuralDecompileCert

open NeuralDecompileCert.TropicalMicroscope

-- Negative control 10: Dropping the `TriangleFree` guard on Target 4.4b fails on K_3 (`36 <= 27` is FALSE).
example :
    quadFormA graphK3 (fun _ => 1) * quadFormA graphK3 (fun _ => 1) ≤
    decompiledTarget44b 3 4 4 4 *
      (sumSq 3 (fun _ => 1) * sumSq 3 (fun _ => 1)) := by
  decide
