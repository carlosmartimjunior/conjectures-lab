/- Generated from SEVEN_COVERAGE.json by lean/two-star-domain-zero.cjs. -/
import KazaziTwoStarPayload
import KazaziTwoStar

namespace Kazazi

inductive DomainZeroSplit
  | plain
  | first (block : Fin 7)
  | last (block : Fin 7)
  | interior (block : Fin 7)
  | consecutive (block : Fin 7)
  deriving DecidableEq, Repr

abbrev DomainZeroSplit.extraMarks : DomainZeroSplit → Nat
  | .plain => 0
  | .consecutive _ => 2
  | _ => 1

abbrev DomainZeroSplit.gaps : DomainZeroSplit → Nat
  | .interior _ | .consecutive _ => 8
  | _ => 7

structure DomainZeroModel where
  keys : List (List TwoStarArm)
  split : DomainZeroSplit
  payload : TwoStarPayload (14 + split.extraMarks + split.gaps)
  sourceMarks : List (DecoratedMark (Fin (14 + split.extraMarks)) split.gaps)
  targetMarks : List (DecoratedMark (Fin (14 + split.extraMarks)) split.gaps)
  blockTokens : List (List (GapToken (Fin (14 + split.extraMarks)) split.gaps))
  markedEdges : List (Sym2 (Fin (14 + split.extraMarks)))
  auxiliaryMarks : List (Fin (14 + split.extraMarks) × Fin (14 + split.extraMarks))
  leftMarks : List (Fin (14 + split.extraMarks))
  rightMarks : List (Fin (14 + split.extraMarks))
  baseMarks : List (Fin (14 + split.extraMarks + split.gaps))
  baseSeparators : List (Fin (14 + split.extraMarks + split.gaps))

abbrev DomainZeroModel.Mark (m : DomainZeroModel) := Fin (14 + m.split.extraMarks)
abbrev DomainZeroModel.Gap (m : DomainZeroModel) := Fin m.split.gaps
abbrev DomainZeroModel.Vertex (m : DomainZeroModel) (q : m.Gap → Nat) := GapVertex m.Mark q
abbrev DomainZeroModel.baseSize (m : DomainZeroModel) := 14 + m.split.extraMarks + m.split.gaps
def DomainZeroModel.sourceTokens (m : DomainZeroModel) := gapTourTokens m.sourceMarks
def DomainZeroModel.targetTokens (m : DomainZeroModel) := gapTourTokens m.targetMarks

def domainZeroModels : List DomainZeroModel := [
  { keys := [[(true,.anchor 0)]]
    split := .plain
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20],
      [0,1,2,14,13,12,17,16,15,20,19,18,9,10,11,6,7,8,3,4,5],
      [s(0,8)],
      .route true,
      [0,1,2,14,13,12,17,16,15,20,19,18,9,10,11,6,7,8,3,4,5],
      [[5,4,3,8,0,1,2,14,13,12,17,16,15,20,19,18,9,10,11,6,7],[7,6,5,4,3,8,0,1,2,14,13,12,17,16,15,20,19,18,9,10,11],[3,4,5,6,7,8,0,1,2,14,13,12,17,16,15,20,19,18,9,10,11],[3,4,5,6,7,8,0,1,2,14,13,12,11,10,9,18,19,20,15,16,17]],
      [.pivot 17 false true,.pivot 19 false true,.pivot 5 false false,.pivot 9 true true]⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,some (4,false)),(9,none),(10,some (5,false)),(11,none),(12,some (6,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (4,true)),(8,none),(11,some (5,true)),(10,none),(13,some (6,true)),(12,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 5],[.inl 6,.inr (3,false),.inl 7],[.inl 8,.inr (4,false),.inl 9],[.inl 10,.inr (5,false),.inl 11],[.inl 12,.inr (6,false),.inl 13]]
    markedEdges := [s(1,2),s(3,4),s(5,6),s(7,8),s(9,10),s(11,12),s(13,0),s(1,9),s(8,11),s(10,13),s(12,6),s(7,4),s(5,2),s(3,0),s(0,5)]
    auxiliaryMarks := [(0,5)]
    leftMarks := [0,2,4,6,8,10,12]
    rightMarks := [1,3,5,7,9,11,13]
    baseMarks := [0,2,3,5,6,8,9,11,12,14,15,17,18,20]
    baseSeparators := [1,4,7,10,13,16,19] },
  { keys := [[(true,.anchor 1),(false,.last 0)]]
    split := .last 0
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21],
      [0,1,2,3,15,14,13,18,17,16,21,20,19,10,11,12,7,8,9,4,5,6],
      [s(3,9),s(2,13)],
      .route true,
      [2,1,0,6,5,4,9,8,7,12,11,10,19,20,21,16,17,18,13,14,15,3],
      [[3,15,14,13,2,1,0,6,5,4,9,8,7,12,11,10,19,20,21,16,17,18],[4,5,6,0,1,2,13,14,15,3,9,8,7,12,11,10,19,20,21,16,17,18],[15,14,13,2,1,0,6,5,4,3,9,8,7,12,11,10,19,20,21,16,17,18],[18,17,16,15,14,13,2,1,0,6,5,4,3,9,8,7,12,11,10,19,20,21],[10,11,12,7,8,9,3,4,5,6,0,1,2,13,14,15,16,17,18,19,20,21]],
      [.pivot 18 false true,.pivot 10 false false,.pivot 9 false false,.pivot 19 false true,.pivot 19 false false]⟩
    sourceMarks := [(0,some (0,false)),(14,none),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,some (4,false)),(9,none),(10,some (5,false)),(11,none),(12,some (6,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(14,none),(1,none),(9,some (4,true)),(8,none),(11,some (5,true)),(10,none),(13,some (6,true)),(12,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 14,.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 5],[.inl 6,.inr (3,false),.inl 7],[.inl 8,.inr (4,false),.inl 9],[.inl 10,.inr (5,false),.inl 11],[.inl 12,.inr (6,false),.inl 13]]
    markedEdges := [s(14,1),s(1,2),s(3,4),s(5,6),s(7,8),s(9,10),s(11,12),s(13,0),s(14,1),s(1,9),s(8,11),s(10,13),s(12,6),s(7,4),s(5,2),s(3,0),s(1,5),s(8,14)]
    auxiliaryMarks := [(1,5),(8,14)]
    leftMarks := [0,2,4,6,8,10,12]
    rightMarks := [14,3,5,7,9,11,13]
    baseMarks := [0,3,4,6,7,9,10,12,13,15,16,18,19,21,2]
    baseSeparators := [1,5,8,11,14,17,20] },
  { keys := [[(false,.anchor 1)]]
    split := .plain
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20],
      [0,1,2,14,13,12,17,16,15,20,19,18,9,10,11,6,7,8,3,4,5],
      [s(2,12)],
      .route true,
      [2,1,0,5,4,3,8,7,6,11,10,9,18,19,20,15,16,17,12,13,14],
      [[14,13,12,2,1,0,5,4,3,8,7,6,11,10,9,18,19,20,15,16,17],[17,16,15,14,13,12,2,1,0,5,4,3,8,7,6,11,10,9,18,19,20],[9,10,11,6,7,8,3,4,5,0,1,2,12,13,14,15,16,17,18,19,20]],
      [.pivot 18 false true,.pivot 18 false true,.pivot 18 false false]⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,some (4,false)),(9,none),(10,some (5,false)),(11,none),(12,some (6,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (4,true)),(8,none),(11,some (5,true)),(10,none),(13,some (6,true)),(12,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 5],[.inl 6,.inr (3,false),.inl 7],[.inl 8,.inr (4,false),.inl 9],[.inl 10,.inr (5,false),.inl 11],[.inl 12,.inr (6,false),.inl 13]]
    markedEdges := [s(1,2),s(3,4),s(5,6),s(7,8),s(9,10),s(11,12),s(13,0),s(1,9),s(8,11),s(10,13),s(12,6),s(7,4),s(5,2),s(3,0),s(1,8)]
    auxiliaryMarks := [(1,8)]
    leftMarks := [0,2,4,6,8,10,12]
    rightMarks := [1,3,5,7,9,11,13]
    baseMarks := [0,2,3,5,6,8,9,11,12,14,15,17,18,20]
    baseSeparators := [1,4,7,10,13,16,19] },
  { keys := [[(false,.anchor 2)]]
    split := .plain
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20],
      [0,1,2,14,13,12,17,16,15,20,19,18,9,10,11,6,7,8,3,4,5],
      [s(3,12)],
      .bridge,
      [7,8,9,10,11,6,5,4,3,12,13,14,2,1,0,20,19,18,17,16,15],
      [[7,8,3,4,5,6,11,10,9,18,19,20,0,1,2,14,13,12,17,16,15]],
      []⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,some (4,false)),(9,none),(10,some (5,false)),(11,none),(12,some (6,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (4,true)),(8,none),(11,some (5,true)),(10,none),(13,some (6,true)),(12,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 5],[.inl 6,.inr (3,false),.inl 7],[.inl 8,.inr (4,false),.inl 9],[.inl 10,.inr (5,false),.inl 11],[.inl 12,.inr (6,false),.inl 13]]
    markedEdges := [s(1,2),s(3,4),s(5,6),s(7,8),s(9,10),s(11,12),s(13,0),s(1,9),s(8,11),s(10,13),s(12,6),s(7,4),s(5,2),s(3,0),s(2,8)]
    auxiliaryMarks := [(2,8)]
    leftMarks := [0,2,4,6,8,10,12]
    rightMarks := [1,3,5,7,9,11,13]
    baseMarks := [0,2,3,5,6,8,9,11,12,14,15,17,18,20]
    baseSeparators := [1,4,7,10,13,16,19] },
  { keys := [[(true,.anchor 3)]]
    split := .plain
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20],
      [0,1,2,14,13,12,17,16,15,20,19,18,9,10,11,6,7,8,3,4,5],
      [s(5,8)],
      .bridge,
      [6,7,8,5,4,3,2,1,0,20,19,18,9,10,11,12,13,14,15,16,17],
      [[0,1,2,3,4,5,8,7,6,11,10,9,18,19,20,15,14,13,12,17,16]],
      []⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,some (4,false)),(9,none),(10,some (5,false)),(11,none),(12,some (6,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (4,true)),(8,none),(11,some (5,true)),(10,none),(13,some (6,true)),(12,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 5],[.inl 6,.inr (3,false),.inl 7],[.inl 8,.inr (4,false),.inl 9],[.inl 10,.inr (5,false),.inl 11],[.inl 12,.inr (6,false),.inl 13]]
    markedEdges := [s(1,2),s(3,4),s(5,6),s(7,8),s(9,10),s(11,12),s(13,0),s(1,9),s(8,11),s(10,13),s(12,6),s(7,4),s(5,2),s(3,0),s(3,5)]
    auxiliaryMarks := [(3,5)]
    leftMarks := [0,2,4,6,8,10,12]
    rightMarks := [1,3,5,7,9,11,13]
    baseMarks := [0,2,3,5,6,8,9,11,12,14,15,17,18,20]
    baseSeparators := [1,4,7,10,13,16,19] },
  { keys := [[(false,.anchor 3)]]
    split := .plain
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20],
      [0,1,2,14,13,12,17,16,15,20,19,18,9,10,11,6,7,8,3,4,5],
      [s(5,12)],
      .route true,
      [0,1,2,14,13,12,17,16,15,20,19,18,9,10,11,6,7,8,3,4,5],
      [[5,4,3,8,7,6,11,10,9,18,19,20,0,1,2,14,13,12,17,16,15],[13,14,2,1,0,20,19,18,9,10,11,6,7,8,3,4,5,12,17,16,15],[2,1,0,20,19,18,9,10,11,6,7,8,3,4,5,12,17,16,15,14,13],[8,7,6,11,10,9,18,19,20,0,1,2,3,4,5,12,17,16,15,14,13]],
      [.pivot 9 false true,.pivot 17 false false,.pivot 19 true false,.pivot 12 false false]⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,some (4,false)),(9,none),(10,some (5,false)),(11,none),(12,some (6,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (4,true)),(8,none),(11,some (5,true)),(10,none),(13,some (6,true)),(12,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 5],[.inl 6,.inr (3,false),.inl 7],[.inl 8,.inr (4,false),.inl 9],[.inl 10,.inr (5,false),.inl 11],[.inl 12,.inr (6,false),.inl 13]]
    markedEdges := [s(1,2),s(3,4),s(5,6),s(7,8),s(9,10),s(11,12),s(13,0),s(1,9),s(8,11),s(10,13),s(12,6),s(7,4),s(5,2),s(3,0),s(3,8)]
    auxiliaryMarks := [(3,8)]
    leftMarks := [0,2,4,6,8,10,12]
    rightMarks := [1,3,5,7,9,11,13]
    baseMarks := [0,2,3,5,6,8,9,11,12,14,15,17,18,20]
    baseSeparators := [1,4,7,10,13,16,19] },
  { keys := [[(true,.anchor 7)]]
    split := .plain
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20],
      [0,1,2,14,13,12,17,16,15,20,19,18,9,10,11,6,7,8,3,4,5],
      [s(8,11)],
      .route true,
      [6,7,8,3,4,5,0,1,2,14,13,12,17,16,15,20,19,18,9,10,11],
      [[3,4,5,0,1,2,14,13,12,17,16,15,20,19,18,9,10,11,8,7,6],[0,1,2,14,13,12,17,16,15,20,19,18,9,10,11,8,7,6,5,4,3],[3,4,5,6,7,8,11,10,9,18,19,20,0,1,2,14,13,12,17,16,15]],
      [.pivot 18 true false,.pivot 18 true false,.pivot 9 false true]⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,some (4,false)),(9,none),(10,some (5,false)),(11,none),(12,some (6,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (4,true)),(8,none),(11,some (5,true)),(10,none),(13,some (6,true)),(12,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 5],[.inl 6,.inr (3,false),.inl 7],[.inl 8,.inr (4,false),.inl 9],[.inl 10,.inr (5,false),.inl 11],[.inl 12,.inr (6,false),.inl 13]]
    markedEdges := [s(1,2),s(3,4),s(5,6),s(7,8),s(9,10),s(11,12),s(13,0),s(1,9),s(8,11),s(10,13),s(12,6),s(7,4),s(5,2),s(3,0),s(5,7)]
    auxiliaryMarks := [(5,7)]
    leftMarks := [0,2,4,6,8,10,12]
    rightMarks := [1,3,5,7,9,11,13]
    baseMarks := [0,2,3,5,6,8,9,11,12,14,15,17,18,20]
    baseSeparators := [1,4,7,10,13,16,19] },
  { keys := [[(false,.anchor 5)],[(true,.anchor 8)]]
    split := .plain
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20],
      [0,1,2,14,13,12,17,16,15,20,19,18,9,10,11,6,7,8,3,4,5],
      [s(8,12)],
      .route false,
      [8,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,12,11,10,9],
      [[8,7,6,5,4,3,2,1,0,20,19,18,9,10,11,12,13,14,15,16,17],[11,10,9,18,19,20,0,1,2,3,4,5,6,7,8,12,13,14,15,16,17],[5,4,3,2,1,0,20,19,18,9,10,11,6,7,8,12,13,14,15,16,17]],
      [.pivot 9 true true,.pivot 15 false false,.pivot 12 false false]⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,some (4,false)),(9,none),(10,some (5,false)),(11,none),(12,some (6,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (4,true)),(8,none),(11,some (5,true)),(10,none),(13,some (6,true)),(12,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 5],[.inl 6,.inr (3,false),.inl 7],[.inl 8,.inr (4,false),.inl 9],[.inl 10,.inr (5,false),.inl 11],[.inl 12,.inr (6,false),.inl 13]]
    markedEdges := [s(1,2),s(3,4),s(5,6),s(7,8),s(9,10),s(11,12),s(13,0),s(1,9),s(8,11),s(10,13),s(12,6),s(7,4),s(5,2),s(3,0),s(5,8)]
    auxiliaryMarks := [(5,8)]
    leftMarks := [0,2,4,6,8,10,12]
    rightMarks := [1,3,5,7,9,11,13]
    baseMarks := [0,2,3,5,6,8,9,11,12,14,15,17,18,20]
    baseSeparators := [1,4,7,10,13,16,19] },
  { keys := [[(true,.anchor 9)]]
    split := .plain
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20],
      [0,1,2,14,13,12,17,16,15,20,19,18,9,10,11,6,7,8,3,4,5],
      [s(8,14)],
      .route false,
      [8,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,12,11,10,9],
      [[9,10,11,12,13,14,8,7,6,5,4,3,2,1,0,20,19,18,17,16,15],[15,16,17,18,9,10,11,12,13,14,8,7,6,5,4,3,2,1,0,20,19],[0,1,2,3,4,5,6,7,8,14,13,12,11,10,9,18,17,16,15,20,19],[0,1,2,3,4,5,6,7,8,14,13,12,11,10,9,18,19,20,15,16,17]],
      [.pivot 15 false true,.pivot 17 false true,.pivot 19 false false,.pivot 5 true true]⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,some (4,false)),(9,none),(10,some (5,false)),(11,none),(12,some (6,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (4,true)),(8,none),(11,some (5,true)),(10,none),(13,some (6,true)),(12,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 5],[.inl 6,.inr (3,false),.inl 7],[.inl 8,.inr (4,false),.inl 9],[.inl 10,.inr (5,false),.inl 11],[.inl 12,.inr (6,false),.inl 13]]
    markedEdges := [s(1,2),s(3,4),s(5,6),s(7,8),s(9,10),s(11,12),s(13,0),s(1,9),s(8,11),s(10,13),s(12,6),s(7,4),s(5,2),s(3,0),s(5,9)]
    auxiliaryMarks := [(5,9)]
    leftMarks := [0,2,4,6,8,10,12]
    rightMarks := [1,3,5,7,9,11,13]
    baseMarks := [0,2,3,5,6,8,9,11,12,14,15,17,18,20]
    baseSeparators := [1,4,7,10,13,16,19] },
  { keys := [[(true,.anchor 10)]]
    split := .plain
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20],
      [0,1,2,14,13,12,17,16,15,20,19,18,9,10,11,6,7,8,3,4,5],
      [s(8,15)],
      .route false,
      [8,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,12,11,10,9],
      [[8,7,6,5,4,3,2,1,0,20,19,18,9,10,11,12,13,14,15,16,17],[14,13,12,11,10,9,18,19,20,0,1,2,3,4,5,6,7,8,15,16,17],[11,10,9,18,19,20,0,1,2,3,4,5,6,7,8,15,16,17,12,13,14]],
      [.pivot 9 true true,.pivot 18 false false,.pivot 18 true false]⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,some (4,false)),(9,none),(10,some (5,false)),(11,none),(12,some (6,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (4,true)),(8,none),(11,some (5,true)),(10,none),(13,some (6,true)),(12,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 5],[.inl 6,.inr (3,false),.inl 7],[.inl 8,.inr (4,false),.inl 9],[.inl 10,.inr (5,false),.inl 11],[.inl 12,.inr (6,false),.inl 13]]
    markedEdges := [s(1,2),s(3,4),s(5,6),s(7,8),s(9,10),s(11,12),s(13,0),s(1,9),s(8,11),s(10,13),s(12,6),s(7,4),s(5,2),s(3,0),s(5,10)]
    auxiliaryMarks := [(5,10)]
    leftMarks := [0,2,4,6,8,10,12]
    rightMarks := [1,3,5,7,9,11,13]
    baseMarks := [0,2,3,5,6,8,9,11,12,14,15,17,18,20]
    baseSeparators := [1,4,7,10,13,16,19] },
  { keys := [[(true,.anchor 11)]]
    split := .plain
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20],
      [0,1,2,14,13,12,17,16,15,20,19,18,9,10,11,6,7,8,3,4,5],
      [s(8,17)],
      .route false,
      [8,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,12,11,10,9],
      [[9,10,11,12,13,14,15,16,17,8,7,6,5,4,3,2,1,0,20,19,18]],
      [.pivot 12 false true]⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,some (4,false)),(9,none),(10,some (5,false)),(11,none),(12,some (6,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (4,true)),(8,none),(11,some (5,true)),(10,none),(13,some (6,true)),(12,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 5],[.inl 6,.inr (3,false),.inl 7],[.inl 8,.inr (4,false),.inl 9],[.inl 10,.inr (5,false),.inl 11],[.inl 12,.inr (6,false),.inl 13]]
    markedEdges := [s(1,2),s(3,4),s(5,6),s(7,8),s(9,10),s(11,12),s(13,0),s(1,9),s(8,11),s(10,13),s(12,6),s(7,4),s(5,2),s(3,0),s(5,11)]
    auxiliaryMarks := [(5,11)]
    leftMarks := [0,2,4,6,8,10,12]
    rightMarks := [1,3,5,7,9,11,13]
    baseMarks := [0,2,3,5,6,8,9,11,12,14,15,17,18,20]
    baseSeparators := [1,4,7,10,13,16,19] },
  { keys := [[(true,.anchor 13)]]
    split := .plain
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20],
      [0,1,2,14,13,12,17,16,15,20,19,18,9,10,11,6,7,8,3,4,5],
      [s(8,20)],
      .bridge,
      [4,3,2,1,0,5,6,7,8,20,19,18,9,10,11,12,13,14,15,16,17],
      [[4,3,8,7,6,5,0,1,2,14,13,12,11,10,9,18,19,20,15,16,17]],
      []⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,some (4,false)),(9,none),(10,some (5,false)),(11,none),(12,some (6,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (4,true)),(8,none),(11,some (5,true)),(10,none),(13,some (6,true)),(12,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 5],[.inl 6,.inr (3,false),.inl 7],[.inl 8,.inr (4,false),.inl 9],[.inl 10,.inr (5,false),.inl 11],[.inl 12,.inr (6,false),.inl 13]]
    markedEdges := [s(1,2),s(3,4),s(5,6),s(7,8),s(9,10),s(11,12),s(13,0),s(1,9),s(8,11),s(10,13),s(12,6),s(7,4),s(5,2),s(3,0),s(5,13)]
    auxiliaryMarks := [(5,13)]
    leftMarks := [0,2,4,6,8,10,12]
    rightMarks := [1,3,5,7,9,11,13]
    baseMarks := [0,2,3,5,6,8,9,11,12,14,15,17,18,20]
    baseSeparators := [1,4,7,10,13,16,19] },
  { keys := [[(true,.first 0)]]
    split := .first 0
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21],
      [0,1,2,3,15,14,13,18,17,16,21,20,19,10,11,12,7,8,9,4,5,6],
      [s(1,9)],
      .bridge,
      [7,8,9,1,2,3,4,5,6,0,21,20,19,10,11,12,13,14,15,16,17,18],
      [[0,6,5,4,3,2,1,9,8,7,12,11,10,19,20,21,16,15,14,13,18,17]],
      []⟩
    sourceMarks := [(0,none),(14,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,some (4,false)),(9,none),(10,some (5,false)),(11,none),(12,some (6,false)),(13,none)]
    targetMarks := [(0,none),(14,some (0,false)),(1,none),(9,some (4,true)),(8,none),(11,some (5,true)),(10,none),(13,some (6,true)),(12,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inl 14,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 5],[.inl 6,.inr (3,false),.inl 7],[.inl 8,.inr (4,false),.inl 9],[.inl 10,.inr (5,false),.inl 11],[.inl 12,.inr (6,false),.inl 13]]
    markedEdges := [s(0,14),s(1,2),s(3,4),s(5,6),s(7,8),s(9,10),s(11,12),s(13,0),s(0,14),s(1,9),s(8,11),s(10,13),s(12,6),s(7,4),s(5,2),s(3,0),s(5,14)]
    auxiliaryMarks := [(5,14)]
    leftMarks := [14,2,4,6,8,10,12]
    rightMarks := [1,3,5,7,9,11,13]
    baseMarks := [0,3,4,6,7,9,10,12,13,15,16,18,19,21,1]
    baseSeparators := [2,5,8,11,14,17,20] },
  { keys := [[(true,.first 4)]]
    split := .first 6
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21],
      [0,1,2,14,13,12,17,16,15,21,20,19,18,9,10,11,6,7,8,3,4,5],
      [s(8,19)],
      .route true,
      [12,13,14,2,1,0,5,4,3,8,7,6,11,10,9,18,19,20,21,15,16,17],
      [[6,7,8,3,4,5,0,1,2,14,13,12,11,10,9,18,19,20,21,15,16,17],[6,7,8,3,4,5,0,1,2,14,13,12,11,10,9,18,17,16,15,21,20,19],[3,4,5,0,1,2,14,13,12,11,10,9,18,17,16,15,21,20,19,8,7,6],[0,1,2,14,13,12,11,10,9,18,17,16,15,21,20,19,8,7,6,5,4,3]],
      [.pivot 12 false false,.pivot 6 true true,.pivot 19 true false,.pivot 19 true false]⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,some (4,false)),(9,none),(10,some (5,false)),(11,none),(12,none),(14,some (6,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (4,true)),(8,none),(11,some (5,true)),(10,none),(13,some (6,true)),(14,none),(12,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 5],[.inl 6,.inr (3,false),.inl 7],[.inl 8,.inr (4,false),.inl 9],[.inl 10,.inr (5,false),.inl 11],[.inl 12,.inl 14,.inr (6,false),.inl 13]]
    markedEdges := [s(1,2),s(3,4),s(5,6),s(7,8),s(9,10),s(11,12),s(12,14),s(13,0),s(1,9),s(8,11),s(10,13),s(14,12),s(12,6),s(7,4),s(5,2),s(3,0),s(5,14)]
    auxiliaryMarks := [(5,14)]
    leftMarks := [0,2,4,6,8,10,14]
    rightMarks := [1,3,5,7,9,11,13]
    baseMarks := [0,2,3,5,6,8,9,11,12,14,15,17,18,21,19]
    baseSeparators := [1,4,7,10,13,16,20] },
  { keys := [[(true,.last 3)]]
    split := .last 3
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21],
      [0,1,2,15,14,13,18,17,16,21,20,19,9,10,11,12,6,7,8,3,4,5],
      [s(8,11)],
      .bridge,
      [1,2,3,4,5,0,21,20,19,9,10,11,8,7,6,12,13,14,15,16,17,18],
      [[1,0,5,4,3,2,15,14,13,12,6,7,8,11,10,9,19,20,21,16,17,18]],
      []⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(14,none),(7,none),(8,some (4,false)),(9,none),(10,some (5,false)),(11,none),(12,some (6,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (4,true)),(8,none),(11,some (5,true)),(10,none),(13,some (6,true)),(12,none),(6,some (3,false)),(14,none),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 5],[.inl 6,.inr (3,false),.inl 14,.inl 7],[.inl 8,.inr (4,false),.inl 9],[.inl 10,.inr (5,false),.inl 11],[.inl 12,.inr (6,false),.inl 13]]
    markedEdges := [s(1,2),s(3,4),s(5,6),s(14,7),s(7,8),s(9,10),s(11,12),s(13,0),s(1,9),s(8,11),s(10,13),s(12,6),s(14,7),s(7,4),s(5,2),s(3,0),s(5,14)]
    auxiliaryMarks := [(5,14)]
    leftMarks := [0,2,4,6,8,10,12]
    rightMarks := [1,3,5,14,9,11,13]
    baseMarks := [0,2,3,5,6,8,9,12,13,15,16,18,19,21,11]
    baseSeparators := [1,4,7,10,14,17,20] },
  { keys := [[(true,.interior 4)]]
    split := .interior 4
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],
      [0,1,2,16,15,14,13,12,19,18,17,22,21,20,9,10,11,6,7,8,3,4,5],
      [s(8,14)],
      .route false,
      [8,7,6,5,4,3,2,1,0,22,21,20,19,18,17,16,15,14,13,12,11,10,9],
      [[8,7,6,5,4,3,2,1,0,22,21,20,9,10,11,12,13,14,15,16,17,18,19],[13,12,11,10,9,20,21,22,0,1,2,3,4,5,6,7,8,14,15,16,17,18,19],[11,10,9,20,21,22,0,1,2,3,4,5,6,7,8,14,15,16,17,18,19,12,13],[5,4,3,2,1,0,22,21,20,9,10,11,6,7,8,14,15,16,17,18,19,12,13]],
      [.pivot 11 true true,.pivot 17 false false,.pivot 21 true false,.pivot 12 false false]⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,some (4,false)),(14,some (5,false)),(9,none),(10,some (6,false)),(11,none),(12,some (7,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (5,true)),(14,some (4,true)),(8,none),(11,some (6,true)),(10,none),(13,some (7,true)),(12,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 5],[.inl 6,.inr (3,false),.inl 7],[.inl 8,.inr (4,false),.inl 14,.inr (5,false),.inl 9],[.inl 10,.inr (6,false),.inl 11],[.inl 12,.inr (7,false),.inl 13]]
    markedEdges := [s(1,2),s(3,4),s(5,6),s(7,8),s(9,10),s(11,12),s(13,0),s(1,9),s(8,11),s(10,13),s(12,6),s(7,4),s(5,2),s(3,0),s(5,14)]
    auxiliaryMarks := [(5,14)]
    leftMarks := [0,2,4,6,8,14,10,12]
    rightMarks := [1,3,5,7,14,9,11,13]
    baseMarks := [0,2,3,5,6,8,9,11,12,16,17,19,20,22,14]
    baseSeparators := [1,4,7,10,13,15,18,21] },
  { keys := [[(true,.interior 5)]]
    split := .interior 5
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],
      [0,1,2,14,13,12,19,18,17,16,15,22,21,20,9,10,11,6,7,8,3,4,5],
      [s(8,17)],
      .route false,
      [8,7,6,5,4,3,2,1,0,22,21,20,19,18,17,16,15,14,13,12,11,10,9],
      [[8,7,6,5,4,3,2,1,0,22,21,20,9,10,11,12,13,14,15,16,17,18,19],[16,15,14,13,12,11,10,9,20,21,22,0,1,2,3,4,5,6,7,8,17,18,19],[11,10,9,20,21,22,0,1,2,3,4,5,6,7,8,17,18,19,12,13,14,15,16],[5,4,3,2,1,0,22,21,20,9,10,11,6,7,8,17,18,19,12,13,14,15,16]],
      [.pivot 11 true true,.pivot 20 false false,.pivot 18 true false,.pivot 12 false false]⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,some (4,false)),(9,none),(10,some (5,false)),(14,some (6,false)),(11,none),(12,some (7,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (4,true)),(8,none),(11,some (6,true)),(14,some (5,true)),(10,none),(13,some (7,true)),(12,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 5],[.inl 6,.inr (3,false),.inl 7],[.inl 8,.inr (4,false),.inl 9],[.inl 10,.inr (5,false),.inl 14,.inr (6,false),.inl 11],[.inl 12,.inr (7,false),.inl 13]]
    markedEdges := [s(1,2),s(3,4),s(5,6),s(7,8),s(9,10),s(11,12),s(13,0),s(1,9),s(8,11),s(10,13),s(12,6),s(7,4),s(5,2),s(3,0),s(5,14)]
    auxiliaryMarks := [(5,14)]
    leftMarks := [0,2,4,6,8,10,14,12]
    rightMarks := [1,3,5,7,9,14,11,13]
    baseMarks := [0,2,3,5,6,8,9,11,12,14,15,19,20,22,17]
    baseSeparators := [1,4,7,10,13,16,18,21] },
  { keys := [[(true,.consecutive 2 false),(false,.consecutive 2 true)]]
    split := .consecutive 2
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23],
      [0,1,2,17,16,15,20,19,18,23,22,21,12,13,14,6,7,8,9,10,11,3,4,5],
      [s(8,11),s(9,15)],
      .bridge,
      [5,4,3,2,1,0,23,22,21,12,13,14,6,7,8,11,10,9,15,16,17,18,19,20],
      [[1,0,5,4,3,2,17,16,15,9,10,11,8,7,6,14,13,12,21,22,23,18,19,20]],
      []⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(14,none),(15,some (3,false)),(5,none),(6,some (4,false)),(7,none),(8,some (5,false)),(9,none),(10,some (6,false)),(11,none),(12,some (7,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (5,true)),(8,none),(11,some (6,true)),(10,none),(13,some (7,true)),(12,none),(6,some (4,false)),(7,none),(4,some (2,false)),(14,none),(15,some (3,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 14,.inl 15,.inr (3,false),.inl 5],[.inl 6,.inr (4,false),.inl 7],[.inl 8,.inr (5,false),.inl 9],[.inl 10,.inr (6,false),.inl 11],[.inl 12,.inr (7,false),.inl 13]]
    markedEdges := [s(1,2),s(3,4),s(14,15),s(5,6),s(7,8),s(9,10),s(11,12),s(13,0),s(1,9),s(8,11),s(10,13),s(12,6),s(7,4),s(14,15),s(5,2),s(3,0),s(5,14),s(8,15)]
    auxiliaryMarks := [(5,14),(8,15)]
    leftMarks := [0,2,4,15,6,8,10,12]
    rightMarks := [1,3,14,5,7,9,11,13]
    baseMarks := [0,2,3,5,6,11,12,14,15,17,18,20,21,23,8,9]
    baseSeparators := [1,4,7,10,13,16,19,22] },
  { keys := [[(true,.consecutive 3 false),(false,.consecutive 3 true)]]
    split := .consecutive 3
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23],
      [0,1,2,17,16,15,20,19,18,23,22,21,9,10,11,12,13,14,6,7,8,3,4,5],
      [s(8,11),s(12,15)],
      .bridge,
      [5,4,3,2,1,0,23,22,21,9,10,11,8,7,6,14,13,12,15,16,17,18,19,20],
      [[1,0,5,4,3,2,17,16,15,12,13,14,6,7,8,11,10,9,21,22,23,18,19,20]],
      []⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(14,none),(15,some (4,false)),(7,none),(8,some (5,false)),(9,none),(10,some (6,false)),(11,none),(12,some (7,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (5,true)),(8,none),(11,some (6,true)),(10,none),(13,some (7,true)),(12,none),(6,some (3,false)),(14,none),(15,some (4,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 5],[.inl 6,.inr (3,false),.inl 14,.inl 15,.inr (4,false),.inl 7],[.inl 8,.inr (5,false),.inl 9],[.inl 10,.inr (6,false),.inl 11],[.inl 12,.inr (7,false),.inl 13]]
    markedEdges := [s(1,2),s(3,4),s(5,6),s(14,15),s(7,8),s(9,10),s(11,12),s(13,0),s(1,9),s(8,11),s(10,13),s(12,6),s(14,15),s(7,4),s(5,2),s(3,0),s(5,14),s(8,15)]
    auxiliaryMarks := [(5,14),(8,15)]
    leftMarks := [0,2,4,6,15,8,10,12]
    rightMarks := [1,3,5,14,7,9,11,13]
    baseMarks := [0,2,3,5,6,8,9,14,15,17,18,20,21,23,11,12]
    baseSeparators := [1,4,7,10,13,16,19,22] },
  { keys := [[(true,.consecutive 0 true),(false,.consecutive 0 false)]]
    split := .consecutive 0
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23],
      [0,1,2,3,4,5,17,16,15,20,19,18,23,22,21,12,13,14,9,10,11,6,7,8],
      [s(3,11),s(2,15)],
      .route true,
      [2,1,0,8,7,6,11,10,9,14,13,12,21,22,23,18,19,20,15,16,17,5,4,3],
      [[3,4,5,17,16,15,2,1,0,8,7,6,11,10,9,14,13,12,21,22,23,18,19,20],[6,7,8,0,1,2,15,16,17,5,4,3,11,10,9,14,13,12,21,22,23,18,19,20],[17,16,15,2,1,0,8,7,6,5,4,3,11,10,9,14,13,12,21,22,23,18,19,20],[20,19,18,17,16,15,2,1,0,8,7,6,5,4,3,11,10,9,14,13,12,21,22,23],[12,13,14,9,10,11,3,4,5,6,7,8,0,1,2,15,16,17,18,19,20,21,22,23]],
      [.pivot 18 false true,.pivot 12 false false,.pivot 9 false false,.pivot 21 false true,.pivot 21 false false]⟩
    sourceMarks := [(0,some (0,false)),(14,none),(15,some (1,false)),(1,none),(2,some (2,false)),(3,none),(4,some (3,false)),(5,none),(6,some (4,false)),(7,none),(8,some (5,false)),(9,none),(10,some (6,false)),(11,none),(12,some (7,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(14,none),(15,some (1,false)),(1,none),(9,some (5,true)),(8,none),(11,some (6,true)),(10,none),(13,some (7,true)),(12,none),(6,some (4,false)),(7,none),(4,some (3,false)),(5,none),(2,some (2,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 14,.inl 15,.inr (1,false),.inl 1],[.inl 2,.inr (2,false),.inl 3],[.inl 4,.inr (3,false),.inl 5],[.inl 6,.inr (4,false),.inl 7],[.inl 8,.inr (5,false),.inl 9],[.inl 10,.inr (6,false),.inl 11],[.inl 12,.inr (7,false),.inl 13]]
    markedEdges := [s(14,15),s(1,2),s(3,4),s(5,6),s(7,8),s(9,10),s(11,12),s(13,0),s(14,15),s(1,9),s(8,11),s(10,13),s(12,6),s(7,4),s(5,2),s(3,0),s(5,15),s(8,14)]
    auxiliaryMarks := [(5,15),(8,14)]
    leftMarks := [0,15,2,4,6,8,10,12]
    rightMarks := [14,1,3,5,7,9,11,13]
    baseMarks := [0,5,6,8,9,11,12,14,15,17,18,20,21,23,2,3]
    baseSeparators := [1,4,7,10,13,16,19,22] },
  { keys := [[(true,.consecutive 1 true),(false,.consecutive 1 false)]]
    split := .consecutive 1
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23],
      [0,1,2,17,16,15,20,19,18,23,22,21,12,13,14,9,10,11,3,4,5,6,7,8],
      [s(6,11),s(5,15)],
      .route true,
      [15,16,17,2,1,0,8,7,6,5,4,3,11,10,9,14,13,12,21,22,23,18,19,20],
      [[6,7,8,0,1,2,17,16,15,5,4,3,11,10,9,14,13,12,21,22,23,18,19,20],[3,4,5,15,16,17,2,1,0,8,7,6,11,10,9,14,13,12,21,22,23,18,19,20],[17,16,15,5,4,3,2,1,0,8,7,6,11,10,9,14,13,12,21,22,23,18,19,20],[20,19,18,17,16,15,5,4,3,2,1,0,8,7,6,11,10,9,14,13,12,21,22,23],[12,13,14,9,10,11,6,7,8,0,1,2,3,4,5,15,16,17,18,19,20,21,22,23]],
      [.pivot 9 false false,.pivot 12 false false,.pivot 6 false false,.pivot 21 false true,.pivot 21 false false]⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(14,none),(15,some (2,false)),(3,none),(4,some (3,false)),(5,none),(6,some (4,false)),(7,none),(8,some (5,false)),(9,none),(10,some (6,false)),(11,none),(12,some (7,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (5,true)),(8,none),(11,some (6,true)),(10,none),(13,some (7,true)),(12,none),(6,some (4,false)),(7,none),(4,some (3,false)),(5,none),(2,some (1,false)),(14,none),(15,some (2,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 14,.inl 15,.inr (2,false),.inl 3],[.inl 4,.inr (3,false),.inl 5],[.inl 6,.inr (4,false),.inl 7],[.inl 8,.inr (5,false),.inl 9],[.inl 10,.inr (6,false),.inl 11],[.inl 12,.inr (7,false),.inl 13]]
    markedEdges := [s(1,2),s(14,15),s(3,4),s(5,6),s(7,8),s(9,10),s(11,12),s(13,0),s(1,9),s(8,11),s(10,13),s(12,6),s(7,4),s(5,2),s(14,15),s(3,0),s(5,15),s(8,14)]
    auxiliaryMarks := [(5,15),(8,14)]
    leftMarks := [0,2,15,4,6,8,10,12]
    rightMarks := [1,14,3,5,7,9,11,13]
    baseMarks := [0,2,3,8,9,11,12,14,15,17,18,20,21,23,5,6]
    baseSeparators := [1,4,7,10,13,16,19,22] },
  { keys := [[(true,.consecutive 6 true),(false,.consecutive 6 false)]]
    split := .consecutive 6
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23],
      [0,1,2,14,13,12,17,16,15,23,22,21,20,19,18,9,10,11,6,7,8,3,4,5],
      [s(8,21),s(12,20)],
      .bridge,
      [5,4,3,2,1,0,23,22,21,8,7,6,11,10,9,18,19,20,12,13,14,15,16,17],
      [[1,0,5,4,3,2,14,13,12,20,19,18,9,10,11,6,7,8,21,22,23,15,16,17]],
      []⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,some (4,false)),(9,none),(10,some (5,false)),(11,none),(12,some (6,false)),(14,none),(15,some (7,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (4,true)),(8,none),(11,some (5,true)),(10,none),(13,some (7,true)),(15,none),(14,some (6,true)),(12,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 5],[.inl 6,.inr (3,false),.inl 7],[.inl 8,.inr (4,false),.inl 9],[.inl 10,.inr (5,false),.inl 11],[.inl 12,.inr (6,false),.inl 14,.inl 15,.inr (7,false),.inl 13]]
    markedEdges := [s(1,2),s(3,4),s(5,6),s(7,8),s(9,10),s(11,12),s(14,15),s(13,0),s(1,9),s(8,11),s(10,13),s(15,14),s(12,6),s(7,4),s(5,2),s(3,0),s(5,15),s(8,14)]
    auxiliaryMarks := [(5,15),(8,14)]
    leftMarks := [0,2,4,6,8,10,12,15]
    rightMarks := [1,3,5,7,9,11,14,13]
    baseMarks := [0,2,3,5,6,8,9,11,12,14,15,17,18,23,20,21]
    baseSeparators := [1,4,7,10,13,16,19,22] },
  { keys := [[(false,.anchor 6)]]
    split := .plain
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20],
      [0,1,2,14,13,12,17,16,15,20,19,18,9,10,11,6,7,8,3,4,5],
      [s(9,12)],
      .route false,
      [8,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,12,11,10,9],
      [[8,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,12,9,10,11],[5,4,3,2,1,0,20,19,18,17,16,15,14,13,12,9,10,11,6,7,8],[2,1,0,20,19,18,17,16,15,14,13,12,9,10,11,6,7,8,3,4,5]],
      [.pivot 3 true true,.pivot 18 true false,.pivot 18 true false]⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,some (4,false)),(9,none),(10,some (5,false)),(11,none),(12,some (6,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (4,true)),(8,none),(11,some (5,true)),(10,none),(13,some (6,true)),(12,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 5],[.inl 6,.inr (3,false),.inl 7],[.inl 8,.inr (4,false),.inl 9],[.inl 10,.inr (5,false),.inl 11],[.inl 12,.inr (6,false),.inl 13]]
    markedEdges := [s(1,2),s(3,4),s(5,6),s(7,8),s(9,10),s(11,12),s(13,0),s(1,9),s(8,11),s(10,13),s(12,6),s(7,4),s(5,2),s(3,0),s(6,8)]
    auxiliaryMarks := [(6,8)]
    leftMarks := [0,2,4,6,8,10,12]
    rightMarks := [1,3,5,7,9,11,13]
    baseMarks := [0,2,3,5,6,8,9,11,12,14,15,17,18,20]
    baseSeparators := [1,4,7,10,13,16,19] },
  { keys := [[(false,.anchor 10)]]
    split := .plain
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20],
      [0,1,2,14,13,12,17,16,15,20,19,18,9,10,11,6,7,8,3,4,5],
      [s(12,15)],
      .bridge,
      [1,0,20,19,18,17,16,15,12,13,14,2,3,4,5,6,11,10,9,8,7],
      [[7,8,3,4,5,6,11,10,9,18,17,16,15,12,13,14,2,1,0,20,19]],
      []⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,some (4,false)),(9,none),(10,some (5,false)),(11,none),(12,some (6,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (4,true)),(8,none),(11,some (5,true)),(10,none),(13,some (6,true)),(12,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 5],[.inl 6,.inr (3,false),.inl 7],[.inl 8,.inr (4,false),.inl 9],[.inl 10,.inr (5,false),.inl 11],[.inl 12,.inr (6,false),.inl 13]]
    markedEdges := [s(1,2),s(3,4),s(5,6),s(7,8),s(9,10),s(11,12),s(13,0),s(1,9),s(8,11),s(10,13),s(12,6),s(7,4),s(5,2),s(3,0),s(8,10)]
    auxiliaryMarks := [(8,10)]
    leftMarks := [0,2,4,6,8,10,12]
    rightMarks := [1,3,5,7,9,11,13]
    baseMarks := [0,2,3,5,6,8,9,11,12,14,15,17,18,20]
    baseSeparators := [1,4,7,10,13,16,19] },
  { keys := [[(false,.anchor 13)]]
    split := .plain
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20],
      [0,1,2,14,13,12,17,16,15,20,19,18,9,10,11,6,7,8,3,4,5],
      [s(12,20)],
      .bridge,
      [4,5,6,7,8,3,2,1,0,20,19,18,9,10,11,12,13,14,15,16,17],
      [[4,5,0,1,2,3,8,7,6,11,10,9,18,19,20,12,13,14,15,16,17]],
      []⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,some (4,false)),(9,none),(10,some (5,false)),(11,none),(12,some (6,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (4,true)),(8,none),(11,some (5,true)),(10,none),(13,some (6,true)),(12,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 5],[.inl 6,.inr (3,false),.inl 7],[.inl 8,.inr (4,false),.inl 9],[.inl 10,.inr (5,false),.inl 11],[.inl 12,.inr (6,false),.inl 13]]
    markedEdges := [s(1,2),s(3,4),s(5,6),s(7,8),s(9,10),s(11,12),s(13,0),s(1,9),s(8,11),s(10,13),s(12,6),s(7,4),s(5,2),s(3,0),s(8,13)]
    auxiliaryMarks := [(8,13)]
    leftMarks := [0,2,4,6,8,10,12]
    rightMarks := [1,3,5,7,9,11,13]
    baseMarks := [0,2,3,5,6,8,9,11,12,14,15,17,18,20]
    baseSeparators := [1,4,7,10,13,16,19] },
  { keys := [[(false,.first 2)]]
    split := .first 2
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21],
      [0,1,2,15,14,13,18,17,16,21,20,19,10,11,12,6,7,8,9,3,4,5],
      [s(7,13)],
      .route false,
      [6,5,4,3,2,1,0,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7],
      [[7,8,9,10,11,12,6,5,4,3,2,1,0,21,20,19,18,17,16,15,14,13],[13,7,8,9,10,11,12,6,5,4,3,2,1,0,21,20,19,18,17,16,15,14],[14,13,7,8,9,10,11,12,6,5,4,3,2,1,0,21,20,19,18,17,16,15],[15,14,13,7,8,9,10,11,12,6,5,4,3,2,1,0,21,20,19,18,17,16],[3,4,5,6,12,11,10,9,8,7,13,14,15,2,1,0,21,20,19,18,17,16],[10,11,12,6,5,4,3,9,8,7,13,14,15,2,1,0,21,20,19,18,17,16]],
      [.pivot 16 false true,.pivot 21 false true,.pivot 21 false true,.pivot 21 false true,.pivot 13 false false,.pivot 7 false false]⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,none),(14,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,some (4,false)),(9,none),(10,some (5,false)),(11,none),(12,some (6,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (4,true)),(8,none),(11,some (5,true)),(10,none),(13,some (6,true)),(12,none),(6,some (3,false)),(7,none),(4,none),(14,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inl 14,.inr (2,false),.inl 5],[.inl 6,.inr (3,false),.inl 7],[.inl 8,.inr (4,false),.inl 9],[.inl 10,.inr (5,false),.inl 11],[.inl 12,.inr (6,false),.inl 13]]
    markedEdges := [s(1,2),s(3,4),s(4,14),s(5,6),s(7,8),s(9,10),s(11,12),s(13,0),s(1,9),s(8,11),s(10,13),s(12,6),s(7,4),s(4,14),s(5,2),s(3,0),s(8,14)]
    auxiliaryMarks := [(8,14)]
    leftMarks := [0,2,14,6,8,10,12]
    rightMarks := [1,3,5,7,9,11,13]
    baseMarks := [0,2,3,5,6,9,10,12,13,15,16,18,19,21,7]
    baseSeparators := [1,4,8,11,14,17,20] },
  { keys := [[(false,.first 3)]]
    split := .first 3
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21],
      [0,1,2,15,14,13,18,17,16,21,20,19,9,10,11,12,6,7,8,3,4,5],
      [s(10,13)],
      .bridge,
      [1,2,3,4,5,0,21,20,19,9,8,7,6,12,11,10,13,14,15,16,17,18],
      [[1,0,5,4,3,2,15,14,13,10,11,12,6,7,8,9,19,20,21,16,17,18]],
      []⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,none),(14,some (3,false)),(7,none),(8,some (4,false)),(9,none),(10,some (5,false)),(11,none),(12,some (6,false)),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (4,true)),(8,none),(11,some (5,true)),(10,none),(13,some (6,true)),(12,none),(6,none),(14,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 5],[.inl 6,.inl 14,.inr (3,false),.inl 7],[.inl 8,.inr (4,false),.inl 9],[.inl 10,.inr (5,false),.inl 11],[.inl 12,.inr (6,false),.inl 13]]
    markedEdges := [s(1,2),s(3,4),s(5,6),s(6,14),s(7,8),s(9,10),s(11,12),s(13,0),s(1,9),s(8,11),s(10,13),s(12,6),s(6,14),s(7,4),s(5,2),s(3,0),s(8,14)]
    auxiliaryMarks := [(8,14)]
    leftMarks := [0,2,4,14,8,10,12]
    rightMarks := [1,3,5,7,9,11,13]
    baseMarks := [0,2,3,5,6,8,9,12,13,15,16,18,19,21,10]
    baseSeparators := [1,4,7,11,14,17,20] },
  { keys := [[(false,.last 4)]]
    split := .last 6
    payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21],
      [0,1,2,14,13,12,17,16,15,21,20,19,18,9,10,11,6,7,8,3,4,5],
      [s(12,20)],
      .bridge,
      [1,0,21,15,16,17,18,19,20,12,13,14,2,3,4,5,6,11,10,9,8,7],
      [[7,8,3,4,5,6,11,10,9,18,17,16,15,21,0,1,2,14,13,12,20,19]],
      []⟩
    sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,some (4,false)),(9,none),(10,some (5,false)),(11,none),(12,some (6,false)),(14,none),(13,none)]
    targetMarks := [(0,some (0,false)),(1,none),(9,some (4,true)),(8,none),(11,some (5,true)),(10,none),(13,none),(14,some (6,true)),(12,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
    blockTokens := [[.inl 0,.inr (0,false),.inl 1],[.inl 2,.inr (1,false),.inl 3],[.inl 4,.inr (2,false),.inl 5],[.inl 6,.inr (3,false),.inl 7],[.inl 8,.inr (4,false),.inl 9],[.inl 10,.inr (5,false),.inl 11],[.inl 12,.inr (6,false),.inl 14,.inl 13]]
    markedEdges := [s(1,2),s(3,4),s(5,6),s(7,8),s(9,10),s(11,12),s(14,13),s(13,0),s(1,9),s(8,11),s(10,13),s(13,14),s(12,6),s(7,4),s(5,2),s(3,0),s(8,14)]
    auxiliaryMarks := [(8,14)]
    leftMarks := [0,2,4,6,8,10,12]
    rightMarks := [1,3,5,7,9,11,14]
    baseMarks := [0,2,3,5,6,8,9,11,12,14,15,17,18,21,20]
    baseSeparators := [1,4,7,10,13,16,19] }
]

def domainZeroCert : TwoStarDomainCert where
  anchors := 14
  lengthFloor := [2,2,2,2,2,2,2]
  freeBlocks := [0,1,2,3,4,5,6]
  leftCenter := 8
  rightCenter := 5
  growth := [.forward,.forward,.backward,.backward,.one true,.one true,.forward]
  models := [[(true,.anchor 0)],[(true,.anchor 1),(false,.last 0)],[(false,.anchor 1)],[(false,.anchor 2)],[(true,.anchor 3)],[(false,.anchor 3)],[(true,.anchor 7)],[(false,.anchor 5)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.first 0)],[(true,.first 4)],[(true,.last 3)],[(true,.interior 4)],[(true,.interior 5)],[(true,.consecutive 2 false),(false,.consecutive 2 true)],[(true,.consecutive 3 false),(false,.consecutive 3 true)],[(true,.consecutive 0 true),(false,.consecutive 0 false)],[(true,.consecutive 1 true),(false,.consecutive 1 false)],[(true,.consecutive 6 true),(false,.consecutive 6 false)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 2)],[(false,.first 3)],[(false,.last 4)]]
  rows := [
    ⟨0,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)]]⟩,
    ⟨1,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.first 0)],[(false,.last 0),(true,.anchor 1)]]⟩,
    ⟨2,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)]]⟩,
    ⟨3,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.first 0)],[(false,.last 0),(true,.anchor 1)]]⟩,
    ⟨4,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 2)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)]]⟩,
    ⟨5,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 2)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.first 0)],[(false,.last 0),(true,.anchor 1)]]⟩,
    ⟨6,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 2)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)]]⟩,
    ⟨7,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 2)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.first 0)],[(false,.last 0),(true,.anchor 1)]]⟩,
    ⟨8,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 3)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.last 3)]]⟩,
    ⟨9,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 3)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.first 0)],[(true,.last 3)],[(false,.last 0),(true,.anchor 1)]]⟩,
    ⟨10,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 3)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.last 3)]]⟩,
    ⟨11,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 3)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.first 0)],[(true,.last 3)],[(false,.last 0),(true,.anchor 1)]]⟩,
    ⟨12,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 2)],[(false,.first 3)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.last 3)]]⟩,
    ⟨13,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 2)],[(false,.first 3)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.first 0)],[(true,.last 3)],[(false,.last 0),(true,.anchor 1)]]⟩,
    ⟨14,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 2)],[(false,.first 3)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.last 3)]]⟩,
    ⟨15,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 2)],[(false,.first 3)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.first 0)],[(true,.last 3)],[(false,.last 0),(true,.anchor 1)]]⟩,
    ⟨16,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.last 4)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.first 4)]]⟩,
    ⟨17,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.last 4)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.first 0)],[(true,.first 4)],[(false,.last 0),(true,.anchor 1)]]⟩,
    ⟨18,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.last 4)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.first 4)]]⟩,
    ⟨19,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.last 4)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.first 0)],[(true,.first 4)],[(false,.last 0),(true,.anchor 1)]]⟩,
    ⟨20,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 2)],[(false,.last 4)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.first 4)]]⟩,
    ⟨21,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 2)],[(false,.last 4)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.first 0)],[(true,.first 4)],[(false,.last 0),(true,.anchor 1)]]⟩,
    ⟨22,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 2)],[(false,.last 4)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.first 4)]]⟩,
    ⟨23,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 2)],[(false,.last 4)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.first 0)],[(true,.first 4)],[(false,.last 0),(true,.anchor 1)]]⟩,
    ⟨24,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 3)],[(false,.last 4)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.last 3)],[(true,.first 4)]]⟩,
    ⟨25,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 3)],[(false,.last 4)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.first 0)],[(true,.last 3)],[(true,.first 4)],[(false,.last 0),(true,.anchor 1)]]⟩,
    ⟨26,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 3)],[(false,.last 4)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.last 3)],[(true,.first 4)]]⟩,
    ⟨27,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 3)],[(false,.last 4)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.first 0)],[(true,.last 3)],[(true,.first 4)],[(false,.last 0),(true,.anchor 1)]]⟩,
    ⟨28,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 2)],[(false,.first 3)],[(false,.last 4)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.last 3)],[(true,.first 4)]]⟩,
    ⟨29,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 2)],[(false,.first 3)],[(false,.last 4)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.first 0)],[(true,.last 3)],[(true,.first 4)],[(false,.last 0),(true,.anchor 1)]]⟩,
    ⟨30,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 2)],[(false,.first 3)],[(false,.last 4)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.last 3)],[(true,.first 4)]]⟩,
    ⟨31,[[(false,.anchor 1)],[(false,.anchor 2)],[(false,.anchor 3)],[(false,.anchor 5)],[(false,.anchor 6)],[(false,.anchor 10)],[(false,.anchor 13)],[(false,.first 2)],[(false,.first 3)],[(false,.last 4)],[(true,.anchor 0)],[(true,.anchor 3)],[(true,.anchor 7)],[(true,.anchor 8)],[(true,.anchor 9)],[(true,.anchor 10)],[(true,.anchor 11)],[(true,.anchor 13)],[(true,.first 0)],[(true,.last 3)],[(true,.first 4)],[(false,.last 0),(true,.anchor 1)]]⟩
  ]

end Kazazi

#print axioms Kazazi.DomainZeroSplit
#print axioms Kazazi.DomainZeroSplit.extraMarks
#print axioms Kazazi.DomainZeroSplit.gaps
#print axioms Kazazi.DomainZeroModel
#print axioms Kazazi.DomainZeroModel.Mark
#print axioms Kazazi.DomainZeroModel.Gap
#print axioms Kazazi.DomainZeroModel.Vertex
#print axioms Kazazi.DomainZeroModel.baseSize
#print axioms Kazazi.DomainZeroModel.sourceTokens
#print axioms Kazazi.DomainZeroModel.targetTokens
#print axioms Kazazi.domainZeroModels
#print axioms Kazazi.domainZeroCert
