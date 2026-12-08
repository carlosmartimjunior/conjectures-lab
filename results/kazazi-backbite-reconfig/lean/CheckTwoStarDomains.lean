import KazaziTwoStar
import Lean.Data.Json.FromToJson.Basic

open Lean Kazazi

private structure ArmInput where
  side : Bool
  tag : Nat
  i : Nat
  deriving FromJson

private def ArmInput.decode (x : ArmInput) : Except String TwoStarArm := do
  let mark ← match x.tag with
    | 0 => pure (.anchor x.i)
    | 1 => pure (.first x.i)
    | 2 => pure (.last x.i)
    | 3 => pure (.interior x.i)
    | 4 => pure (.consecutive x.i false)
    | 5 => pure (.consecutive x.i true)
    | _ => throw "unknown incidence tag"
  return (x.side, mark)

private structure RowInput where
  mask : Nat
  candidates : List (List ArmInput)
  deriving FromJson

private structure DomainInput where
  anchors : Nat
  lengthFloor : List Nat
  freeBlocks : List Nat
  leftCenter : Nat
  rightCenter : Nat
  growth : List Nat
  models : List (List ArmInput)
  rows : List RowInput
  deriving FromJson

private def DomainInput.decode (x : DomainInput) : Except String TwoStarDomainCert := do
  let growth ← x.growth.mapM fun n => match n with
    | 0 => pure (.one false)
    | 1 => pure (.one true)
    | 2 => pure .same
    | 3 => pure .forward
    | 4 => pure .backward
    | _ => throw "unknown growth rule"
  let models ← x.models.mapM (List.mapM ArmInput.decode)
  let rows ← x.rows.mapM fun row => do
    let candidates ← row.candidates.mapM (List.mapM ArmInput.decode)
    pure ⟨row.mask, candidates⟩
  return ⟨x.anchors, x.lengthFloor, x.freeBlocks, x.leftCenter, x.rightCenter, growth, models, rows⟩

def main : IO Unit := do
  let stream ← IO.getStdin
  let mut count := 0
  let mut masks := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    let row : Except String TwoStarDomainCert := do
      let json ← Json.parse line
      let data : DomainInput ← fromJson? json
      data.decode
    match row with
    | .error msg => throw (IO.userError s!"domain {count}: {msg}")
    | .ok cert =>
      unless checkTwoStarDomainCert cert do
        throw (IO.userError s!"rejected domain {count}")
      count := count + 1
      masks := masks + cert.rows.length
  unless count == 56 do throw (IO.userError s!"expected 56 domains, read {count}")
  IO.println s!"Two-Star: {count} domains, {masks} occupancy masks accepted"

#print axioms main

