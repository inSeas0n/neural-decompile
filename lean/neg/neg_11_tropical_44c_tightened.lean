import NeuralDecompileCert

open NeuralDecompileCert.TropicalMicroscope

private def adjC4 (u v : Nat) : Bool :=
  (Nat.beq u 0 && (Nat.beq v 1 || Nat.beq v 3)) ||
  (Nat.beq u 1 && (Nat.beq v 0 || Nat.beq v 2)) ||
  (Nat.beq u 2 && (Nat.beq v 1 || Nat.beq v 3)) ||
  (Nat.beq u 3 && (Nat.beq v 2 || Nat.beq v 0))

private def graphC4 : SimpleGraph 4 where
  adj := adjC4
  symm := by
    intro u v hu hv
    match u, hu with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      match v, hv with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  irrefl := by
    intro u hu
    match u, hu with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private def vecAlt4 (u : Nat) : Int :=
  match Nat.beq u 0 || Nat.beq u 2 with
  | true => 1
  | false => -1

-- Negative control 11: Tightening Target 4.4c by -1 ULP fails on C_4 (`32 <= 24` is FALSE).
example :
    quadFormL2 graphC4 vecAlt4 ≤
    2 * (decompiledTarget44c 4 4 4 4 4 - 1) * sumSq 4 vecAlt4 := by
  decide
