import NeuralDecompileCert.Pep.Nonconvex
import NeuralDecompileCert.Pep.NonconvexT5
import NeuralDecompileCert.Pep.ConvexOpt
import NeuralDecompileCert.Pep.ConvexAnytimeT3
import NeuralDecompileCert.Pep.ConvexAnytimeT4
import NeuralDecompileCert.Pep.ConvexAnytimeT5
import NeuralDecompileCert.Pep.V22Phase1
import NeuralDecompileCert.Pep.V22Phase2
import NeuralDecompileCert.Pep.V22Phase3

/-!
  PepSchedules.lean — Aggregator for all 62 Exact-Integer Pure-Init Lean 4.37.0 PEP SOS Certificates
  (Nonconvex T=2..6 GD & Momentum, Convex Optimal T=4..5, Convex Anytime GD T=3..5,
   Convex Momentum Anytime T=3,5,7,10 beating Silver T=3/7/15, and
   Strongly Convex Momentum Anytime F_{1/10,1} T=3,5 & F_{1/100,1} T=5).
-/
