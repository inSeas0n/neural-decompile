-- Hard-Negative Control 2: Corrupted SOS matrix entry (-1) must fail buildSosMat equality.
def dot : List Int → List Int → Int | [], _ => 0 | _, [] => 0 | a :: as, b :: bs => a * b + dot as bs
def vecAdd : List Int → List Int → List Int | [], _ => [] | _, [] => [] | a :: as, b :: bs => (a + b) :: vecAdd as bs
def vecScale (c : Int) : List Int → List Int | [] => [] | a :: as => (c * a) :: vecScale c as
def vecZero : Nat → List Int | 0 => [] | n + 1 => 0 :: vecZero n
def matZero (d : Nat) : Nat → List (List Int) | 0 => [] | r + 1 => vecZero d :: matZero d r
def matAdd : List (List Int) → List (List Int) → List (List Int) | [], _ => [] | _, [] => [] | r1 :: rs1, r2 :: rs2 => vecAdd r1 r2 :: matAdd rs1 rs2
def matScale (c : Int) : List (List Int) → List (List Int) | [] => [] | r :: rs => vecScale c r :: matScale c rs
def outerMat (u v : List Int) : List (List Int) := u.map (fun ui => vecScale ui v)
def buildSosMat (d : Nat) : List (Int × List Int) → List (List Int)
  | [] => matZero d d | (c, u) :: rest => matAdd (matScale c (outerMat u u)) (buildSosMat d rest)

theorem neg_pep_02_broken_sos_diag :
    [[0, 0], [0, 1]] = buildSosMat 2 [(1, [1, 0]), (1, [0, 1])] := by decide
