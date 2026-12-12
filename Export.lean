module

public import Wowii.Encode

@[expose] public section

open Wowii402

/-- Writes one DIMACS file per case into `cnf/`. -/
def dimacs (cnf : List Rup.Clause) : String :=
  let maxVar := cnf.foldl (fun m c => c.foldl (fun m l => max m (l / 2)) m) 0
  let body := cnf.map fun c =>
    String.intercalate " " (c.map fun l =>
      if l % 2 == 0 then toString (l / 2) else "-" ++ toString (l / 2)) ++ " 0\n"
  s!"p cnf {maxVar} {cnf.length}\n" ++ String.join body

def main : IO Unit := do
  IO.FS.createDirAll "cnf"
  for (n, t, a, b) in cases do
    IO.FS.writeFile s!"cnf/{n}_{t}_{a}_{b}.cnf" (dimacs (encode n t a b))
  IO.println s!"{cases.length} formulas"
