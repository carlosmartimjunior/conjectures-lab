import KazaziMarkedRoute
import Mathlib.Tactic.IntervalCases
namespace Kazazi.FourSwitch
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
def shortBlock : MarkedRouteModel := {
  marks := 8, gaps := 3, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10],[0,1,8,9,10,5,6,7,2,3,4],[],.route false,[0,10,9,8,7,6,5,4,3,2,1],[[1,2,3,4,0,10,9,8,7,6,5],[5,6,7,8,1,2,3,4,0,10,9],[0,4,3,2,1,8,7,6,5,10,9],[2,3,4,0,1,8,7,6,5,10,9],[8,1,0,4,3,2,7,6,5,10,9]],[.pivot 7 false true,.pivot 7 false true,.pivot 9 false false,.pivot 4 false false,.pivot 6 false false]⟩
  sourceMarks := [(0,none),(1,none),(2,some (0,false)),(3,none),(4,some (1,false)),(5,none),(6,some (2,false)),(7,none)], targetMarks := [(0,none),(1,none),(6,some (2,false)),(7,none),(4,some (1,false)),(5,none),(2,some (0,false)),(3,none)]
  markedEdges := [s(0,1),s(1,2),s(3,4),s(5,6),s(0,7),s(1,6),s(4,7),s(2,5),s(0,3)], auxiliaryMarks := []
  leftMarks := [2,4,6], rightMarks := [3,5,7]
  baseMarks := [0,1,2,4,5,7,8,10], baseSeparators := [3,6,9] }
private theorem shortBlock_geometry : shortBlock.checkGeometry = true := by rfl
private theorem shortBlock_route : shortBlock.payload.check shortBlock.cost = true := by rfl
def central1_02 : MarkedRouteModel := {
  marks := 9, gaps := 3, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,9,10,11,6,7,8,3,4,5],[s(1,3)],.route false,[0,11,10,9,8,7,6,5,4,3,2,1],[[1,2,3,4,5,0,11,10,9,8,7,6],[2,1,3,4,5,0,11,10,9,8,7,6],[6,7,8,9,2,1,3,4,5,0,11,10],[0,5,4,3,1,2,9,8,7,6,11,10],[3,4,5,0,1,2,9,8,7,6,11,10],[9,2,1,0,5,4,3,8,7,6,11,10]],[.pivot 7 false true,.pivot 2 false false,.pivot 8 false true,.pivot 10 false false,.pivot 4 false false,.pivot 7 false false]⟩
  sourceMarks := [(0,none),(1,none),(2,none),(3,some (0,false)),(4,none),(5,some (1,false)),(6,none),(7,some (2,false)),(8,none)], targetMarks := [(0,none),(1,none),(2,none),(7,some (2,false)),(8,none),(5,some (1,false)),(6,none),(3,some (0,false)),(4,none)]
  markedEdges := [s(1,3),s(0,1),s(1,2),s(2,3),s(4,5),s(6,7),s(0,8),s(2,7),s(5,8),s(3,6),s(0,4)], auxiliaryMarks := [(1,3)]
  leftMarks := [3,5,7], rightMarks := [4,6,8]
  baseMarks := [0,1,2,3,5,6,8,9,11], baseSeparators := [4,7,10] }
private theorem central1_02_geometry : central1_02.checkGeometry = true := by rfl
private theorem central1_02_route : central1_02.payload.check central1_02.cost = true := by rfl
def central1_20 : MarkedRouteModel := {
  marks := 9, gaps := 3, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,9,10,11,6,7,8,3,4,5],[s(1,5)],.route false,[1,0,11,10,9,8,7,6,5,4,3,2],[[2,3,4,5,1,0,11,10,9,8,7,6],[6,7,8,9,2,3,4,5,1,0,11,10],[0,1,5,4,3,2,9,8,7,6,11,10],[1,0,5,4,3,2,9,8,7,6,11,10],[3,4,5,0,1,2,9,8,7,6,11,10],[9,2,1,0,5,4,3,8,7,6,11,10]],[.pivot 8 false true,.pivot 8 false true,.pivot 10 false false,.pivot 2 false false,.pivot 5 false false,.pivot 7 false false]⟩
  sourceMarks := [(0,none),(1,none),(2,none),(3,some (0,false)),(4,none),(5,some (1,false)),(6,none),(7,some (2,false)),(8,none)], targetMarks := [(0,none),(1,none),(2,none),(7,some (2,false)),(8,none),(5,some (1,false)),(6,none),(3,some (0,false)),(4,none)]
  markedEdges := [s(1,4),s(0,1),s(1,2),s(2,3),s(4,5),s(6,7),s(0,8),s(2,7),s(5,8),s(3,6),s(0,4)], auxiliaryMarks := [(1,4)]
  leftMarks := [3,5,7], rightMarks := [4,6,8]
  baseMarks := [0,1,2,3,5,6,8,9,11], baseSeparators := [4,7,10] }
private theorem central1_20_geometry : central1_20.checkGeometry = true := by rfl
private theorem central1_20_route : central1_20.payload.check central1_20.cost = true := by rfl
def central1_22 : MarkedRouteModel := {
  marks := 10, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13],[0,1,2,11,12,13,8,9,10,3,4,5,6,7],[s(1,5)],.route false,[1,0,13,12,11,10,9,8,7,6,5,4,3,2],[[1,0,13,12,11,2,3,4,5,6,7,8,9,10],[4,3,2,11,12,13,0,1,5,6,7,8,9,10],[2,11,12,13,0,1,5,6,7,8,9,10,3,4],[0,13,12,11,2,1,5,6,7,8,9,10,3,4],[4,3,10,9,8,7,0,13,12,11,2,1,5,6],[1,2,11,12,13,0,7,8,9,10,3,4,5,6],[6,5,4,3,10,9,8,7,0,1,2,11,12,13],[8,9,10,3,4,5,6,7,0,1,2,11,12,13]],[.pivot 9 true true,.pivot 8 false false,.pivot 12 true false,.pivot 5 false false,.pivot 8 false true,.pivot 12 false false,.pivot 5 false true,.pivot 7 false false]⟩
  sourceMarks := [(0,none),(1,none),(2,none),(3,some (0,false)),(4,some (1,false)),(5,none),(6,some (2,false)),(7,none),(8,some (3,false)),(9,none)], targetMarks := [(0,none),(1,none),(2,none),(8,some (3,false)),(9,none),(6,some (2,false)),(7,none),(3,some (0,false)),(4,some (1,false)),(5,none)]
  markedEdges := [s(1,4),s(0,1),s(1,2),s(2,3),s(5,6),s(7,8),s(0,9),s(2,8),s(6,9),s(3,7),s(0,5)], auxiliaryMarks := [(1,4)]
  leftMarks := [3,4,6,8], rightMarks := [4,5,7,9]
  baseMarks := [0,1,2,3,5,7,8,10,11,13], baseSeparators := [4,6,9,12] }
private theorem central1_22_geometry : central1_22.checkGeometry = true := by rfl
private theorem central1_22_route : central1_22.payload.check central1_22.cost = true := by rfl
def central2_02 : MarkedRouteModel := {
  marks := 9, gaps := 3, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,9,10,11,6,7,8,3,4,5],[s(1,6)],.route false,[1,0,11,10,9,8,7,6,5,4,3,2],[[1,0,11,10,9,2,3,4,5,6,7,8],[5,4,3,2,9,10,11,0,1,6,7,8],[8,7,6,1,0,5,4,3,2,9,10,11],[1,0,5,4,3,2,9,10,11,6,7,8],[3,4,5,0,1,2,9,10,11,6,7,8]],[.pivot 7 true true,.pivot 9 false false,.pivot 7 false true,.pivot 9 true false,.pivot 5 false false]⟩
  sourceMarks := [(0,none),(1,none),(2,none),(3,some (0,false)),(4,none),(5,some (1,false)),(6,none),(7,some (2,false)),(8,none)], targetMarks := [(0,none),(1,none),(2,none),(7,some (2,false)),(8,none),(5,some (1,false)),(6,none),(3,some (0,false)),(4,none)]
  markedEdges := [s(1,5),s(0,1),s(1,2),s(2,3),s(4,5),s(6,7),s(0,8),s(2,7),s(5,8),s(3,6),s(0,4)], auxiliaryMarks := [(1,5)]
  leftMarks := [3,5,7], rightMarks := [4,6,8]
  baseMarks := [0,1,2,3,5,6,8,9,11], baseSeparators := [4,7,10] }
private theorem central2_02_geometry : central2_02.checkGeometry = true := by rfl
private theorem central2_02_route : central2_02.payload.check central2_02.cost = true := by rfl
def central2_20 : MarkedRouteModel := {
  marks := 9, gaps := 3, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,9,10,11,6,7,8,3,4,5],[s(1,8)],.route false,[0,11,10,9,8,7,6,5,4,3,2,1],[[1,2,3,4,5,0,11,10,9,8,7,6],[6,7,8,1,2,3,4,5,0,11,10,9],[3,4,5,0,11,10,9,2,1,8,7,6],[1,2,9,10,11,0,5,4,3,8,7,6],[6,7,8,3,4,5,0,1,2,9,10,11]],[.pivot 7 false true,.pivot 9 false true,.pivot 7 true false,.pivot 9 false false,.pivot 5 false true]⟩
  sourceMarks := [(0,none),(1,none),(2,none),(3,some (0,false)),(4,none),(5,some (1,false)),(6,none),(7,some (2,false)),(8,none)], targetMarks := [(0,none),(1,none),(2,none),(7,some (2,false)),(8,none),(5,some (1,false)),(6,none),(3,some (0,false)),(4,none)]
  markedEdges := [s(1,6),s(0,1),s(1,2),s(2,3),s(4,5),s(6,7),s(0,8),s(2,7),s(5,8),s(3,6),s(0,4)], auxiliaryMarks := [(1,6)]
  leftMarks := [3,5,7], rightMarks := [4,6,8]
  baseMarks := [0,1,2,3,5,6,8,9,11], baseSeparators := [4,7,10] }
private theorem central2_20_geometry : central2_20.checkGeometry = true := by rfl
private theorem central2_20_route : central2_20.payload.check central2_20.cost = true := by rfl
def central2_22 : MarkedRouteModel := {
  marks := 10, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13],[0,1,2,11,12,13,6,7,8,9,10,3,4,5],[s(1,8)],.route false,[0,13,12,11,10,9,8,7,6,5,4,3,2,1],[[1,2,3,4,5,0,13,12,11,10,9,8,7,6],[6,7,8,1,2,3,4,5,0,13,12,11,10,9],[0,5,4,3,2,1,8,7,6,13,12,11,10,9],[2,3,4,5,0,1,8,7,6,13,12,11,10,9],[9,10,11,2,3,4,5,0,1,8,7,6,13,12],[1,0,5,4,3,2,11,10,9,8,7,6,13,12],[3,4,5,0,1,2,11,10,9,8,7,6,13,12],[11,2,1,0,5,4,3,10,9,8,7,6,13,12]],[.pivot 9 false true,.pivot 11 false true,.pivot 9 false false,.pivot 5 false false,.pivot 11 false true,.pivot 9 false false,.pivot 5 false false,.pivot 7 false false]⟩
  sourceMarks := [(0,none),(1,none),(2,none),(3,some (0,false)),(4,none),(5,some (1,false)),(6,some (2,false)),(7,none),(8,some (3,false)),(9,none)], targetMarks := [(0,none),(1,none),(2,none),(8,some (3,false)),(9,none),(5,some (1,false)),(6,some (2,false)),(7,none),(3,some (0,false)),(4,none)]
  markedEdges := [s(1,6),s(0,1),s(1,2),s(2,3),s(4,5),s(7,8),s(0,9),s(2,8),s(5,9),s(3,7),s(0,4)], auxiliaryMarks := [(1,6)]
  leftMarks := [3,5,6,8], rightMarks := [4,6,7,9]
  baseMarks := [0,1,2,3,5,6,8,10,11,13], baseSeparators := [4,7,9,12] }
private theorem central2_22_geometry : central2_22.checkGeometry = true := by rfl
private theorem central2_22_route : central2_22.payload.check central2_22.cost = true := by rfl
def central3_02 : MarkedRouteModel := {
  marks := 9, gaps := 3, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,9,10,11,6,7,8,3,4,5],[s(1,9)],.route false,[0,11,10,9,8,7,6,5,4,3,2,1],[[1,2,3,4,5,0,11,10,9,8,7,6],[6,7,8,9,1,2,3,4,5,0,11,10],[0,5,4,3,2,1,9,8,7,6,11,10],[0,5,4,3,2,1,9,10,11,6,7,8],[0,5,4,3,8,7,6,11,10,9,1,2],[2,1,0,5,4,3,8,7,6,11,10,9]],[.pivot 7 false true,.pivot 8 false true,.pivot 10 false false,.pivot 5 true true,.pivot 8 true true,.pivot 10 false true]⟩
  sourceMarks := [(0,none),(1,none),(2,none),(3,some (0,false)),(4,none),(5,some (1,false)),(6,none),(7,some (2,false)),(8,none)], targetMarks := [(0,none),(1,none),(2,none),(7,some (2,false)),(8,none),(5,some (1,false)),(6,none),(3,some (0,false)),(4,none)]
  markedEdges := [s(1,7),s(0,1),s(1,2),s(2,3),s(4,5),s(6,7),s(0,8),s(2,7),s(5,8),s(3,6),s(0,4)], auxiliaryMarks := [(1,7)]
  leftMarks := [3,5,7], rightMarks := [4,6,8]
  baseMarks := [0,1,2,3,5,6,8,9,11], baseSeparators := [4,7,10] }
private theorem central3_02_geometry : central3_02.checkGeometry = true := by rfl
private theorem central3_02_route : central3_02.payload.check central3_02.cost = true := by rfl
def central3_20 : MarkedRouteModel := {
  marks := 9, gaps := 3, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,9,10,11,6,7,8,3,4,5],[s(1,11)],.route false,[0,1,2,3,4,5,6,7,8,9,10,11],[[0,1,11,10,9,8,7,6,5,4,3,2],[2,3,4,5,0,1,11,10,9,8,7,6],[6,7,8,9,2,3,4,5,0,1,11,10],[1,0,5,4,3,2,9,8,7,6,11,10],[3,4,5,0,1,2,9,8,7,6,11,10],[9,2,1,0,5,4,3,8,7,6,11,10]],[.pivot 10 true true,.pivot 8 false true,.pivot 8 false true,.pivot 10 false false,.pivot 5 false false,.pivot 7 false false]⟩
  sourceMarks := [(0,none),(1,none),(2,none),(3,some (0,false)),(4,none),(5,some (1,false)),(6,none),(7,some (2,false)),(8,none)], targetMarks := [(0,none),(1,none),(2,none),(7,some (2,false)),(8,none),(5,some (1,false)),(6,none),(3,some (0,false)),(4,none)]
  markedEdges := [s(1,8),s(0,1),s(1,2),s(2,3),s(4,5),s(6,7),s(0,8),s(2,7),s(5,8),s(3,6),s(0,4)], auxiliaryMarks := [(1,8)]
  leftMarks := [3,5,7], rightMarks := [4,6,8]
  baseMarks := [0,1,2,3,5,6,8,9,11], baseSeparators := [4,7,10] }
private theorem central3_20_geometry : central3_20.checkGeometry = true := by rfl
private theorem central3_20_route : central3_20.payload.check central3_20.cost = true := by rfl
def central3_22 : MarkedRouteModel := {
  marks := 10, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13],[0,1,2,9,10,11,12,13,6,7,8,3,4,5],[s(1,11)],.route false,[0,13,12,11,10,9,8,7,6,5,4,3,2,1],[[1,2,3,4,5,0,13,12,11,10,9,8,7,6],[6,7,8,9,10,11,1,2,3,4,5,0,13,12],[0,5,4,3,2,1,11,10,9,8,7,6,13,12],[2,3,4,5,0,1,11,10,9,8,7,6,13,12],[10,11,1,0,5,4,3,2,9,8,7,6,13,12],[1,0,5,4,3,2,9,8,7,6,13,12,11,10],[3,4,5,0,1,2,9,8,7,6,13,12,11,10],[9,2,1,0,5,4,3,8,7,6,13,12,11,10]],[.pivot 9 false true,.pivot 8 false true,.pivot 12 false false,.pivot 5 false false,.pivot 8 false false,.pivot 12 true false,.pivot 5 false false,.pivot 7 false false]⟩
  sourceMarks := [(0,none),(1,none),(2,none),(3,some (0,false)),(4,none),(5,some (1,false)),(6,none),(7,some (2,false)),(8,some (3,false)),(9,none)], targetMarks := [(0,none),(1,none),(2,none),(7,some (2,false)),(8,some (3,false)),(9,none),(5,some (1,false)),(6,none),(3,some (0,false)),(4,none)]
  markedEdges := [s(1,8),s(0,1),s(1,2),s(2,3),s(4,5),s(6,7),s(0,9),s(2,7),s(5,9),s(3,6),s(0,4)], auxiliaryMarks := [(1,8)]
  leftMarks := [3,5,7,8], rightMarks := [4,6,8,9]
  baseMarks := [0,1,2,3,5,6,8,9,11,13], baseSeparators := [4,7,10,12] }
private theorem central3_22_geometry : central3_22.checkGeometry = true := by rfl
private theorem central3_22_route : central3_22.payload.check central3_22.cost = true := by rfl
def favorable0 : MarkedRouteModel := {
  marks := 8, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,9,10,11,6,7,8,3,4,5],[s(0,3)],.route false,[0,1,2,3,4,5,6,7,8,9,10,11],[[2,1,0,3,4,5,6,7,8,9,10,11],[8,7,6,5,4,3,0,1,2,9,10,11],[5,4,3,0,1,2,9,10,11,6,7,8],[3,4,5,0,1,2,9,10,11,6,7,8]],[.pivot 3 false false,.pivot 9 false false,.pivot 9 true false,.pivot 3 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none)], targetMarks := [(0,some (0,false)),(1,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(0,2),s(1,2),s(3,4),s(5,6),s(0,7),s(1,6),s(4,7),s(2,5),s(0,3)], auxiliaryMarks := [(0,2)]
  leftMarks := [0,2,4,6], rightMarks := [1,3,5,7]
  baseMarks := [0,2,3,5,6,8,9,11], baseSeparators := [1,4,7,10] }
private theorem favorable0_geometry : favorable0.checkGeometry = true := by rfl
private theorem favorable0_route : favorable0.payload.check favorable0.cost = true := by rfl
def favorable1 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,10,11,12,7,8,9,3,4,5,6],[s(0,4)],.route false,[0,1,2,3,4,5,6,7,8,9,10,11,12],[[3,2,1,0,4,5,6,7,8,9,10,11,12],[8,7,6,5,4,0,1,2,3,9,10,11,12],[6,5,4,0,1,2,3,9,10,11,12,7,8],[4,5,6,0,1,2,3,9,10,11,12,7,8],[2,1,0,6,5,4,3,9,10,11,12,7,8],[8,7,12,11,10,2,1,0,6,5,4,3,9]],[.pivot 4 false false,.pivot 9 false false,.pivot 11 true false,.pivot 3 false false,.pivot 6 false false,.pivot 8 false true]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,none),(3,some (1,false)),(4,none),(5,some (2,false)),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(7,some (3,false)),(8,none),(5,some (2,false)),(6,none),(2,none),(3,some (1,false)),(4,none)]
  markedEdges := [s(0,3),s(1,2),s(2,3),s(4,5),s(6,7),s(0,8),s(1,7),s(5,8),s(2,6),s(0,4)], auxiliaryMarks := [(0,3)]
  leftMarks := [0,3,5,7], rightMarks := [1,4,6,8]
  baseMarks := [0,2,3,4,6,7,9,10,12], baseSeparators := [1,5,8,11] }
private theorem favorable1_geometry : favorable1.checkGeometry = true := by rfl
private theorem favorable1_route : favorable1.payload.check favorable1.cost = true := by rfl
def favorable2 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,10,11,12,6,7,8,9,3,4,5],[s(0,7)],.route false,[0,1,2,3,4,5,6,7,8,9,10,11,12],[[6,5,4,3,2,1,0,7,8,9,10,11,12],[11,10,9,8,7,0,1,2,3,4,5,6,12],[10,9,8,7,0,1,2,3,4,5,6,12,11],[9,8,7,0,1,2,3,4,5,6,12,11,10],[2,1,0,7,8,9,3,4,5,6,12,11,10],[1,0,7,8,9,3,4,5,6,12,11,10,2],[0,7,8,9,3,4,5,6,12,11,10,2,1],[0,1,2,10,11,12,6,5,4,3,9,8,7],[6,12,11,10,2,1,0,5,4,3,9,8,7]],[.pivot 7 false false,.pivot 12 false false,.pivot 12 true false,.pivot 12 true false,.pivot 6 false false,.pivot 12 true false,.pivot 12 true false,.pivot 12 true true,.pivot 7 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,none),(5,some (2,false)),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(7,some (3,false)),(8,none),(4,none),(5,some (2,false)),(6,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(0,5),s(1,2),s(3,4),s(4,5),s(6,7),s(0,8),s(1,7),s(4,8),s(2,6),s(0,3)], auxiliaryMarks := [(0,5)]
  leftMarks := [0,2,5,7], rightMarks := [1,3,6,8]
  baseMarks := [0,2,3,5,6,7,9,10,12], baseSeparators := [1,4,8,11] }
private theorem favorable2_geometry : favorable2.checkGeometry = true := by rfl
private theorem favorable2_route : favorable2.payload.check favorable2.cost = true := by rfl
def favorable3 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,10,11,12,6,7,8,9,3,4,5],[s(0,8)],.route false,[2,1,0,12,11,10,9,8,7,6,5,4,3],[[2,1,0,12,11,10,9,3,4,5,6,7,8],[2,1,0,8,7,6,5,4,3,9,10,11,12],[2,1,0,8,7,6,12,11,10,9,3,4,5],[2,1,0,5,4,3,9,10,11,12,6,7,8],[8,7,6,12,11,10,2,1,0,5,4,3,9]],[.pivot 6 true true,.pivot 10 true true,.pivot 7 true true,.pivot 10 true true,.pivot 7 false true]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(7,some (3,false)),(8,none),(4,some (2,false)),(5,none),(6,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(0,5),s(1,2),s(3,4),s(5,6),s(6,7),s(0,8),s(1,7),s(4,8),s(2,6),s(0,3)], auxiliaryMarks := [(0,5)]
  leftMarks := [0,2,4,7], rightMarks := [1,3,5,8]
  baseMarks := [0,2,3,5,6,8,9,10,12], baseSeparators := [1,4,7,11] }
private theorem favorable3_geometry : favorable3.checkGeometry = true := by rfl
private theorem favorable3_route : favorable3.payload.check favorable3.cost = true := by rfl
def favorable4 : MarkedRouteModel := {
  marks := 8, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,9,10,11,6,7,8,3,4,5],[s(0,8)],.route false,[0,1,2,3,4,5,6,7,8,9,10,11],[[0,1,2,3,4,5,6,11,10,9,8,7],[7,8,0,1,2,3,4,5,6,11,10,9],[3,4,5,6,11,10,9,2,1,0,8,7],[0,1,2,9,10,11,6,5,4,3,8,7],[6,11,10,9,2,1,0,5,4,3,8,7]],[.pivot 5 true true,.pivot 10 false true,.pivot 7 true false,.pivot 10 false false,.pivot 7 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none)], targetMarks := [(0,some (0,false)),(1,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(0,5),s(1,2),s(3,4),s(5,6),s(0,7),s(1,6),s(4,7),s(2,5),s(0,3)], auxiliaryMarks := [(0,5)]
  leftMarks := [0,2,4,6], rightMarks := [1,3,5,7]
  baseMarks := [0,2,3,5,6,8,9,11], baseSeparators := [1,4,7,10] }
private theorem favorable4_geometry : favorable4.checkGeometry = true := by rfl
private theorem favorable4_route : favorable4.payload.check favorable4.cost = true := by rfl
def favorable5 : MarkedRouteModel := {
  marks := 8, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,9,10,11,6,7,8,3,4,5],[s(0,9)],.route false,[0,1,2,3,4,5,6,7,8,9,10,11],[[8,7,6,5,4,3,2,1,0,9,10,11],[5,4,3,2,1,0,9,10,11,6,7,8],[2,1,0,9,10,11,6,7,8,3,4,5],[0,1,2,9,10,11,6,7,8,3,4,5]],[.pivot 9 false false,.pivot 9 true false,.pivot 9 true false,.pivot 3 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none)], targetMarks := [(0,some (0,false)),(1,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(0,6),s(1,2),s(3,4),s(5,6),s(0,7),s(1,6),s(4,7),s(2,5),s(0,3)], auxiliaryMarks := [(0,6)]
  leftMarks := [0,2,4,6], rightMarks := [1,3,5,7]
  baseMarks := [0,2,3,5,6,8,9,11], baseSeparators := [1,4,7,10] }
private theorem favorable5_geometry : favorable5.checkGeometry = true := by rfl
private theorem favorable5_route : favorable5.payload.check favorable5.cost = true := by rfl
def favorable6 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,9,10,11,12,6,7,8,3,4,5],[s(0,10)],.route false,[0,1,2,3,4,5,6,7,8,9,10,11,12],[[9,8,7,6,5,4,3,2,1,0,10,11,12],[3,4,5,6,7,8,9,2,1,0,10,11,12],[7,6,5,4,3,8,9,2,1,0,10,11,12],[5,4,3,8,9,2,1,0,10,11,12,6,7],[5,4,3,8,7,6,12,11,10,0,1,2,9],[9,2,1,0,5,4,3,8,7,6,12,11,10]],[.pivot 10 false false,.pivot 7 false false,.pivot 5 false false,.pivot 11 true false,.pivot 9 true true,.pivot 9 false true]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(6,none),(7,some (3,false)),(8,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(0,7),s(1,2),s(3,4),s(5,6),s(6,7),s(0,8),s(1,6),s(4,8),s(2,5),s(0,3)], auxiliaryMarks := [(0,7)]
  leftMarks := [0,2,4,7], rightMarks := [1,3,5,8]
  baseMarks := [0,2,3,5,6,8,9,10,12], baseSeparators := [1,4,7,11] }
private theorem favorable6_geometry : favorable6.checkGeometry = true := by rfl
private theorem favorable6_route : favorable6.payload.check favorable6.cost = true := by rfl
def favorable7 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,10,11,12,7,8,9,4,5,6],[s(1,4)],.route false,[0,12,11,10,9,8,7,6,5,4,3,2,1],[[1,2,3,4,5,6,0,12,11,10,9,8,7],[3,2,1,4,5,6,0,12,11,10,9,8,7],[7,8,9,10,3,2,1,4,5,6,0,12,11],[0,6,5,4,1,2,3,10,9,8,7,12,11],[4,5,6,0,1,2,3,10,9,8,7,12,11],[10,3,2,1,0,6,5,4,9,8,7,12,11]],[.pivot 7 false true,.pivot 3 false false,.pivot 9 false true,.pivot 11 false false,.pivot 4 false false,.pivot 8 false false]⟩
  sourceMarks := [(0,none),(1,some (0,false)),(2,none),(3,some (1,false)),(4,none),(5,some (2,false)),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,none),(1,some (0,false)),(2,none),(7,some (3,false)),(8,none),(5,some (2,false)),(6,none),(3,some (1,false)),(4,none)]
  markedEdges := [s(1,3),s(0,1),s(2,3),s(4,5),s(6,7),s(0,8),s(2,7),s(5,8),s(3,6),s(0,4)], auxiliaryMarks := [(1,3)]
  leftMarks := [1,3,5,7], rightMarks := [2,4,6,8]
  baseMarks := [0,1,3,4,6,7,9,10,12], baseSeparators := [2,5,8,11] }
private theorem favorable7_geometry : favorable7.checkGeometry = true := by rfl
private theorem favorable7_route : favorable7.payload.check favorable7.cost = true := by rfl
def favorable8 : MarkedRouteModel := {
  marks := 10, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13],[0,1,2,3,11,12,13,8,9,10,4,5,6,7],[s(1,5)],.route false,[0,13,12,11,10,9,8,7,6,5,4,3,2,1],[[1,2,3,4,5,6,7,0,13,12,11,10,9,8],[4,3,2,1,5,6,7,0,13,12,11,10,9,8],[8,9,10,4,3,2,1,5,6,7,0,13,12,11],[0,7,6,5,1,2,3,4,10,9,8,13,12,11],[5,6,7,0,1,2,3,4,10,9,8,13,12,11],[3,2,1,0,7,6,5,4,10,9,8,13,12,11]],[.pivot 7 false true,.pivot 4 false false,.pivot 11 false true,.pivot 11 false false,.pivot 4 false false,.pivot 7 false false]⟩
  sourceMarks := [(0,none),(1,some (0,false)),(2,none),(3,none),(4,some (1,false)),(5,none),(6,some (2,false)),(7,none),(8,some (3,false)),(9,none)], targetMarks := [(0,none),(1,some (0,false)),(2,none),(8,some (3,false)),(9,none),(6,some (2,false)),(7,none),(3,none),(4,some (1,false)),(5,none)]
  markedEdges := [s(1,4),s(0,1),s(2,3),s(3,4),s(5,6),s(7,8),s(0,9),s(2,8),s(6,9),s(3,7),s(0,5)], auxiliaryMarks := [(1,4)]
  leftMarks := [1,4,6,8], rightMarks := [2,5,7,9]
  baseMarks := [0,1,3,4,5,7,8,10,11,13], baseSeparators := [2,6,9,12] }
private theorem favorable8_geometry : favorable8.checkGeometry = true := by rfl
private theorem favorable8_route : favorable8.payload.check favorable8.cost = true := by rfl
def favorable9 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,10,11,12,7,8,9,4,5,6],[s(1,7)],.route false,[0,12,11,10,9,8,7,6,5,4,3,2,1],[[1,2,3,4,5,6,0,12,11,10,9,8,7],[7,1,2,3,4,5,6,0,12,11,10,9,8],[8,7,1,2,3,4,5,6,0,12,11,10,9],[9,8,7,1,2,3,4,5,6,0,12,11,10],[3,2,1,7,8,9,4,5,6,0,12,11,10],[10,3,2,1,7,8,9,4,5,6,0,12,11],[11,10,3,2,1,7,8,9,4,5,6,0,12],[0,6,5,4,9,8,7,1,2,3,10,11,12],[7,8,9,4,5,6,0,1,2,3,10,11,12]],[.pivot 7 false true,.pivot 12 false true,.pivot 12 false true,.pivot 12 false true,.pivot 6 false false,.pivot 12 false true,.pivot 12 false true,.pivot 12 false false,.pivot 7 false false]⟩
  sourceMarks := [(0,none),(1,some (0,false)),(2,none),(3,some (1,false)),(4,none),(5,some (2,false)),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,none),(1,some (0,false)),(2,none),(7,some (3,false)),(8,none),(5,some (2,false)),(6,none),(3,some (1,false)),(4,none)]
  markedEdges := [s(1,5),s(0,1),s(2,3),s(4,5),s(6,7),s(0,8),s(2,7),s(5,8),s(3,6),s(0,4)], auxiliaryMarks := [(1,5)]
  leftMarks := [1,3,5,7], rightMarks := [2,4,6,8]
  baseMarks := [0,1,3,4,6,7,9,10,12], baseSeparators := [2,5,8,11] }
private theorem favorable9_geometry : favorable9.checkGeometry = true := by rfl
private theorem favorable9_route : favorable9.payload.check favorable9.cost = true := by rfl
def favorable10 : MarkedRouteModel := {
  marks := 10, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13],[0,1,2,3,11,12,13,7,8,9,10,4,5,6],[s(1,9)],.route false,[0,13,12,11,10,9,8,7,6,5,4,3,2,1],[[1,2,3,4,5,6,0,13,12,11,10,9,8,7],[7,8,9,1,2,3,4,5,6,0,13,12,11,10],[0,6,5,4,3,2,1,9,8,7,13,12,11,10],[0,6,5,4,10,11,12,13,7,8,9,1,2,3],[3,2,1,0,6,5,4,10,11,12,13,7,8,9],[9,8,7,13,12,11,3,2,1,0,6,5,4,10]],[.pivot 8 false true,.pivot 11 false true,.pivot 10 false false,.pivot 10 true true,.pivot 11 false true,.pivot 8 false true]⟩
  sourceMarks := [(0,none),(1,some (0,false)),(2,none),(3,some (1,false)),(4,none),(5,some (2,false)),(6,none),(7,none),(8,some (3,false)),(9,none)], targetMarks := [(0,none),(1,some (0,false)),(2,none),(8,some (3,false)),(9,none),(5,some (2,false)),(6,none),(7,none),(3,some (1,false)),(4,none)]
  markedEdges := [s(1,6),s(0,1),s(2,3),s(4,5),s(6,7),s(7,8),s(0,9),s(2,8),s(5,9),s(3,7),s(0,4)], auxiliaryMarks := [(1,6)]
  leftMarks := [1,3,5,8], rightMarks := [2,4,6,9]
  baseMarks := [0,1,3,4,6,7,9,10,11,13], baseSeparators := [2,5,8,12] }
private theorem favorable10_geometry : favorable10.checkGeometry = true := by rfl
private theorem favorable10_route : favorable10.payload.check favorable10.cost = true := by rfl
def favorable11 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,10,11,12,7,8,9,4,5,6],[s(1,9)],.route false,[0,12,11,10,9,8,7,6,5,4,3,2,1],[[1,2,3,4,5,6,0,12,11,10,9,8,7],[7,8,9,1,2,3,4,5,6,0,12,11,10],[4,5,6,0,12,11,10,3,2,1,9,8,7],[1,2,3,10,11,12,0,6,5,4,9,8,7],[7,8,9,4,5,6,0,1,2,3,10,11,12]],[.pivot 7 false true,.pivot 10 false true,.pivot 7 true false,.pivot 10 false false,.pivot 6 false true]⟩
  sourceMarks := [(0,none),(1,some (0,false)),(2,none),(3,some (1,false)),(4,none),(5,some (2,false)),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,none),(1,some (0,false)),(2,none),(7,some (3,false)),(8,none),(5,some (2,false)),(6,none),(3,some (1,false)),(4,none)]
  markedEdges := [s(1,6),s(0,1),s(2,3),s(4,5),s(6,7),s(0,8),s(2,7),s(5,8),s(3,6),s(0,4)], auxiliaryMarks := [(1,6)]
  leftMarks := [1,3,5,7], rightMarks := [2,4,6,8]
  baseMarks := [0,1,3,4,6,7,9,10,12], baseSeparators := [2,5,8,11] }
private theorem favorable11_geometry : favorable11.checkGeometry = true := by rfl
private theorem favorable11_route : favorable11.payload.check favorable11.cost = true := by rfl
def favorable12 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,10,11,12,7,8,9,4,5,6],[s(1,10)],.route false,[0,12,11,10,9,8,7,6,5,4,3,2,1],[[1,2,3,4,5,6,0,12,11,10,9,8,7],[7,8,9,10,1,2,3,4,5,6,0,12,11],[0,6,5,4,3,2,1,10,9,8,7,12,11],[0,6,5,4,3,2,1,10,11,12,7,8,9],[0,6,5,4,9,8,7,12,11,10,1,2,3],[3,2,1,0,6,5,4,9,8,7,12,11,10]],[.pivot 7 false true,.pivot 9 false true,.pivot 11 false false,.pivot 5 true true,.pivot 9 true true,.pivot 10 false true]⟩
  sourceMarks := [(0,none),(1,some (0,false)),(2,none),(3,some (1,false)),(4,none),(5,some (2,false)),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,none),(1,some (0,false)),(2,none),(7,some (3,false)),(8,none),(5,some (2,false)),(6,none),(3,some (1,false)),(4,none)]
  markedEdges := [s(1,7),s(0,1),s(2,3),s(4,5),s(6,7),s(0,8),s(2,7),s(5,8),s(3,6),s(0,4)], auxiliaryMarks := [(1,7)]
  leftMarks := [1,3,5,7], rightMarks := [2,4,6,8]
  baseMarks := [0,1,3,4,6,7,9,10,12], baseSeparators := [2,5,8,11] }
private theorem favorable12_geometry : favorable12.checkGeometry = true := by rfl
private theorem favorable12_route : favorable12.payload.check favorable12.cost = true := by rfl
def favorable13 : MarkedRouteModel := {
  marks := 10, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13],[0,1,2,3,10,11,12,13,7,8,9,4,5,6],[s(1,11)],.route false,[0,13,12,11,10,9,8,7,6,5,4,3,2,1],[[0,13,12,11,1,2,3,4,5,6,7,8,9,10],[0,13,12,11,1,2,3,10,9,8,7,6,5,4],[4,5,6,0,13,12,11,1,2,3,10,9,8,7],[7,8,9,4,5,6,0,13,12,11,1,2,3,10],[0,6,5,4,9,8,7,13,12,11,1,2,3,10],[10,3,2,1,0,6,5,4,9,8,7,13,12,11]],[.pivot 10 true true,.pivot 7 true true,.pivot 11 false true,.pivot 11 false true,.pivot 7 false false,.pivot 10 false true]⟩
  sourceMarks := [(0,none),(1,some (0,false)),(2,none),(3,some (1,false)),(4,none),(5,some (2,false)),(6,none),(7,none),(8,some (3,false)),(9,none)], targetMarks := [(0,none),(1,some (0,false)),(2,none),(7,none),(8,some (3,false)),(9,none),(5,some (2,false)),(6,none),(3,some (1,false)),(4,none)]
  markedEdges := [s(1,8),s(0,1),s(2,3),s(4,5),s(6,7),s(7,8),s(0,9),s(2,7),s(5,9),s(3,6),s(0,4)], auxiliaryMarks := [(1,8)]
  leftMarks := [1,3,5,8], rightMarks := [2,4,6,9]
  baseMarks := [0,1,3,4,6,7,9,10,11,13], baseSeparators := [2,5,8,12] }
private theorem favorable13_geometry : favorable13.checkGeometry = true := by rfl
private theorem favorable13_route : favorable13.payload.check favorable13.cost = true := by rfl
def favorable14 : MarkedRouteModel := {
  marks := 10, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13],[0,1,2,3,11,12,13,8,9,10,4,5,6,7],[s(2,6)],.route false,[0,1,2,3,4,5,6,7,8,9,10,11,12,13],[[6,5,4,3,2,1,0,7,8,9,10,11,12,13],[3,4,5,6,2,1,0,7,8,9,10,11,12,13],[10,9,8,7,0,1,2,6,5,4,3,11,12,13],[7,0,1,2,6,5,4,3,11,12,13,8,9,10],[2,1,0,7,6,5,4,3,11,12,13,8,9,10],[4,5,6,7,0,1,2,3,11,12,13,8,9,10]],[.pivot 7 false false,.pivot 4 false false,.pivot 11 false false,.pivot 11 true false,.pivot 4 false false,.pivot 7 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,none),(3,some (1,false)),(4,none),(5,none),(6,some (2,false)),(7,none),(8,some (3,false)),(9,none)], targetMarks := [(0,some (0,false)),(1,none),(2,none),(8,some (3,false)),(9,none),(6,some (2,false)),(7,none),(3,some (1,false)),(4,none),(5,none)]
  markedEdges := [s(1,4),s(1,2),s(2,3),s(4,5),s(5,6),s(7,8),s(0,9),s(2,8),s(6,9),s(3,7),s(0,5)], auxiliaryMarks := [(1,4)]
  leftMarks := [0,3,6,8], rightMarks := [1,4,7,9]
  baseMarks := [0,2,3,4,6,7,8,10,11,13], baseSeparators := [1,5,9,12] }
private theorem favorable14_geometry : favorable14.checkGeometry = true := by rfl
private theorem favorable14_route : favorable14.payload.check favorable14.cost = true := by rfl
def favorable15 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,10,11,12,7,8,9,4,5,6],[s(2,6)],.route false,[2,1,0,12,11,10,9,8,7,6,5,4,3],[[3,4,5,6,2,1,0,12,11,10,9,8,7],[7,8,9,10,3,4,5,6,2,1,0,12,11],[0,1,2,6,5,4,3,10,9,8,7,12,11],[2,1,0,6,5,4,3,10,9,8,7,12,11],[4,5,6,0,1,2,3,10,9,8,7,12,11],[10,3,2,1,0,6,5,4,9,8,7,12,11]],[.pivot 9 false true,.pivot 9 false true,.pivot 11 false false,.pivot 3 false false,.pivot 6 false false,.pivot 8 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,none),(3,some (1,false)),(4,none),(5,some (2,false)),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(2,none),(7,some (3,false)),(8,none),(5,some (2,false)),(6,none),(3,some (1,false)),(4,none)]
  markedEdges := [s(1,4),s(1,2),s(2,3),s(4,5),s(6,7),s(0,8),s(2,7),s(5,8),s(3,6),s(0,4)], auxiliaryMarks := [(1,4)]
  leftMarks := [0,3,5,7], rightMarks := [1,4,6,8]
  baseMarks := [0,2,3,4,6,7,9,10,12], baseSeparators := [1,5,8,11] }
private theorem favorable15_geometry : favorable15.checkGeometry = true := by rfl
private theorem favorable15_route : favorable15.payload.check favorable15.cost = true := by rfl
def favorable16 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,10,11,12,7,8,9,4,5,6],[s(2,7)],.route false,[2,1,0,12,11,10,9,8,7,6,5,4,3],[[2,1,0,12,11,10,3,4,5,6,7,8,9],[6,5,4,3,10,11,12,0,1,2,7,8,9],[9,8,7,2,1,0,6,5,4,3,10,11,12],[2,1,0,6,5,4,3,10,11,12,7,8,9],[4,5,6,0,1,2,3,10,11,12,7,8,9]],[.pivot 7 true true,.pivot 10 false false,.pivot 7 false true,.pivot 10 true false,.pivot 6 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,none),(3,some (1,false)),(4,none),(5,some (2,false)),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(2,none),(7,some (3,false)),(8,none),(5,some (2,false)),(6,none),(3,some (1,false)),(4,none)]
  markedEdges := [s(1,5),s(1,2),s(2,3),s(4,5),s(6,7),s(0,8),s(2,7),s(5,8),s(3,6),s(0,4)], auxiliaryMarks := [(1,5)]
  leftMarks := [0,3,5,7], rightMarks := [1,4,6,8]
  baseMarks := [0,2,3,4,6,7,9,10,12], baseSeparators := [1,5,8,11] }
private theorem favorable16_geometry : favorable16.checkGeometry = true := by rfl
private theorem favorable16_route : favorable16.payload.check favorable16.cost = true := by rfl
def favorable17 : MarkedRouteModel := {
  marks := 10, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13],[0,1,2,3,11,12,13,7,8,9,10,4,5,6],[s(2,8)],.route false,[0,1,2,3,4,5,6,7,8,9,10,11,12,13],[[0,1,2,3,4,5,6,7,13,12,11,10,9,8],[0,1,2,8,9,10,11,12,13,7,6,5,4,3],[3,4,5,6,0,1,2,8,9,10,11,12,13,7],[7,13,12,11,3,4,5,6,0,1,2,8,9,10],[2,1,0,6,5,4,3,11,12,13,7,8,9,10],[4,5,6,0,1,2,3,11,12,13,7,8,9,10]],[.pivot 6 true true,.pivot 11 true true,.pivot 10 false true,.pivot 10 false true,.pivot 11 false false,.pivot 6 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,none),(3,some (1,false)),(4,none),(5,none),(6,some (2,false)),(7,none),(8,some (3,false)),(9,none)], targetMarks := [(0,some (0,false)),(1,none),(2,none),(8,some (3,false)),(9,none),(5,none),(6,some (2,false)),(7,none),(3,some (1,false)),(4,none)]
  markedEdges := [s(1,6),s(1,2),s(2,3),s(4,5),s(5,6),s(7,8),s(0,9),s(2,8),s(5,9),s(3,7),s(0,4)], auxiliaryMarks := [(1,6)]
  leftMarks := [0,3,6,8], rightMarks := [1,4,7,9]
  baseMarks := [0,2,3,4,6,7,8,10,11,13], baseSeparators := [1,5,9,12] }
private theorem favorable17_geometry : favorable17.checkGeometry = true := by rfl
private theorem favorable17_route : favorable17.payload.check favorable17.cost = true := by rfl
def favorable18 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,10,11,12,7,8,9,4,5,6],[s(2,9)],.route false,[2,1,0,12,11,10,9,8,7,6,5,4,3],[[3,4,5,6,7,8,9,2,1,0,12,11,10],[10,3,4,5,6,7,8,9,2,1,0,12,11],[11,10,3,4,5,6,7,8,9,2,1,0,12],[0,1,2,9,8,7,6,5,4,3,10,11,12],[7,8,9,2,1,0,6,5,4,3,10,11,12],[7,12,11,10,3,4,5,6,0,1,2,9,8],[8,7,12,11,10,3,4,5,6,0,1,2,9],[2,1,0,6,5,4,3,10,11,12,7,8,9],[4,5,6,0,1,2,3,10,11,12,7,8,9]],[.pivot 6 false true,.pivot 12 false true,.pivot 12 false true,.pivot 12 false false,.pivot 6 false false,.pivot 12 true true,.pivot 12 false true,.pivot 12 false false,.pivot 6 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,none),(3,some (1,false)),(4,none),(5,some (2,false)),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(2,none),(7,some (3,false)),(8,none),(5,some (2,false)),(6,none),(3,some (1,false)),(4,none)]
  markedEdges := [s(1,6),s(1,2),s(2,3),s(4,5),s(6,7),s(0,8),s(2,7),s(5,8),s(3,6),s(0,4)], auxiliaryMarks := [(1,6)]
  leftMarks := [0,3,5,7], rightMarks := [1,4,6,8]
  baseMarks := [0,2,3,4,6,7,9,10,12], baseSeparators := [1,5,8,11] }
private theorem favorable18_geometry : favorable18.checkGeometry = true := by rfl
private theorem favorable18_route : favorable18.payload.check favorable18.cost = true := by rfl
def favorable19 : MarkedRouteModel := {
  marks := 10, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13],[0,1,2,3,10,11,12,13,7,8,9,4,5,6],[s(2,12)],.route false,[2,1,0,13,12,11,10,9,8,7,6,5,4,3],[[3,4,5,6,7,8,9,10,11,12,2,1,0,13],[9,8,7,6,5,4,3,10,11,12,2,1,0,13],[6,5,4,3,10,11,12,2,1,0,13,7,8,9],[3,10,11,12,2,1,0,13,7,8,9,4,5,6],[6,5,4,9,8,7,13,0,1,2,3,10,11,12],[12,11,10,3,2,1,0,6,5,4,9,8,7,13]],[.pivot 4 false true,.pivot 7 false false,.pivot 11 true false,.pivot 11 true false,.pivot 4 false true,.pivot 7 false true]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,none),(3,some (1,false)),(4,none),(5,some (2,false)),(6,none),(7,some (3,false)),(8,none),(9,none)], targetMarks := [(0,some (0,false)),(1,none),(2,none),(7,some (3,false)),(8,none),(9,none),(5,some (2,false)),(6,none),(3,some (1,false)),(4,none)]
  markedEdges := [s(1,8),s(1,2),s(2,3),s(4,5),s(6,7),s(8,9),s(0,9),s(2,7),s(5,9),s(3,6),s(0,4)], auxiliaryMarks := [(1,8)]
  leftMarks := [0,3,5,7], rightMarks := [1,4,6,8]
  baseMarks := [0,2,3,4,6,7,9,10,12,13], baseSeparators := [1,5,8,11] }
private theorem favorable19_geometry : favorable19.checkGeometry = true := by rfl
private theorem favorable19_route : favorable19.payload.check favorable19.cost = true := by rfl
def favorable20 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,10,11,12,7,8,9,4,5,6],[s(2,12)],.route false,[0,1,2,3,4,5,6,7,8,9,10,11,12],[[0,1,2,12,11,10,9,8,7,6,5,4,3],[3,4,5,6,0,1,2,12,11,10,9,8,7],[7,8,9,10,3,4,5,6,0,1,2,12,11],[2,1,0,6,5,4,3,10,9,8,7,12,11],[4,5,6,0,1,2,3,10,9,8,7,12,11],[10,3,2,1,0,6,5,4,9,8,7,12,11]],[.pivot 10 true true,.pivot 9 false true,.pivot 9 false true,.pivot 11 false false,.pivot 6 false false,.pivot 8 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,none),(3,some (1,false)),(4,none),(5,some (2,false)),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(2,none),(7,some (3,false)),(8,none),(5,some (2,false)),(6,none),(3,some (1,false)),(4,none)]
  markedEdges := [s(1,8),s(1,2),s(2,3),s(4,5),s(6,7),s(0,8),s(2,7),s(5,8),s(3,6),s(0,4)], auxiliaryMarks := [(1,8)]
  leftMarks := [0,3,5,7], rightMarks := [1,4,6,8]
  baseMarks := [0,2,3,4,6,7,9,10,12], baseSeparators := [1,5,8,11] }
private theorem favorable20_geometry : favorable20.checkGeometry = true := by rfl
private theorem favorable20_route : favorable20.payload.check favorable20.cost = true := by rfl
def favorable21 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,10,11,12,7,8,9,3,4,5,6],[s(2,5)],.route false,[0,1,2,3,4,5,6,7,8,9,10,11,12],[[5,4,3,2,1,0,6,7,8,9,10,11,12],[3,4,5,2,1,0,6,7,8,9,10,11,12],[8,7,6,0,1,2,5,4,3,9,10,11,12],[6,0,1,2,5,4,3,9,10,11,12,7,8],[2,1,0,6,5,4,3,9,10,11,12,7,8],[8,7,12,11,10,2,1,0,6,5,4,3,9]],[.pivot 6 false false,.pivot 3 false false,.pivot 9 false false,.pivot 11 true false,.pivot 4 false false,.pivot 8 false true]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,none),(5,some (2,false)),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(7,some (3,false)),(8,none),(5,some (2,false)),(6,none),(2,some (1,false)),(3,none),(4,none)]
  markedEdges := [s(1,3),s(1,2),s(3,4),s(4,5),s(6,7),s(0,8),s(1,7),s(5,8),s(2,6),s(0,4)], auxiliaryMarks := [(1,3)]
  leftMarks := [0,2,5,7], rightMarks := [1,3,6,8]
  baseMarks := [0,2,3,5,6,7,9,10,12], baseSeparators := [1,4,8,11] }
private theorem favorable21_geometry : favorable21.checkGeometry = true := by rfl
private theorem favorable21_route : favorable21.payload.check favorable21.cost = true := by rfl
def favorable22 : MarkedRouteModel := {
  marks := 8, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,9,10,11,6,7,8,3,4,5],[s(2,5)],.route false,[2,1,0,11,10,9,8,7,6,5,4,3],[[3,4,5,2,1,0,11,10,9,8,7,6],[6,7,8,3,4,5,2,1,0,11,10,9],[0,1,2,5,4,3,8,7,6,11,10,9],[2,1,0,5,4,3,8,7,6,11,10,9]],[.pivot 9 false true,.pivot 9 false true,.pivot 9 false false,.pivot 3 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none)], targetMarks := [(0,some (0,false)),(1,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(1,3),s(1,2),s(3,4),s(5,6),s(0,7),s(1,6),s(4,7),s(2,5),s(0,3)], auxiliaryMarks := [(1,3)]
  leftMarks := [0,2,4,6], rightMarks := [1,3,5,7]
  baseMarks := [0,2,3,5,6,8,9,11], baseSeparators := [1,4,7,10] }
private theorem favorable22_geometry : favorable22.checkGeometry = true := by rfl
private theorem favorable22_route : favorable22.payload.check favorable22.cost = true := by rfl
def favorable23 : MarkedRouteModel := {
  marks := 8, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,9,10,11,6,7,8,3,4,5],[s(2,6)],.route false,[0,11,10,9,8,7,6,5,4,3,2,1],[[1,2,3,4,5,0,11,10,9,8,7,6],[1,2,6,7,8,9,10,11,0,5,4,3],[1,2,6,7,8,3,4,5,0,11,10,9],[1,2,9,10,11,0,5,4,3,8,7,6],[6,7,8,3,4,5,0,1,2,9,10,11]],[.pivot 7 false true,.pivot 10 true true,.pivot 7 true true,.pivot 10 true true,.pivot 5 false true]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none)], targetMarks := [(0,some (0,false)),(1,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(1,4),s(1,2),s(3,4),s(5,6),s(0,7),s(1,6),s(4,7),s(2,5),s(0,3)], auxiliaryMarks := [(1,4)]
  leftMarks := [0,2,4,6], rightMarks := [1,3,5,7]
  baseMarks := [0,2,3,5,6,8,9,11], baseSeparators := [1,4,7,10] }
private theorem favorable23_geometry : favorable23.checkGeometry = true := by rfl
private theorem favorable23_route : favorable23.payload.check favorable23.cost = true := by rfl
def favorable24 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,10,11,12,6,7,8,9,3,4,5],[s(2,7)],.route false,[0,1,2,3,4,5,6,7,8,9,10,11,12],[[0,1,2,3,4,5,6,12,11,10,9,8,7],[0,1,2,7,8,9,10,11,12,6,5,4,3],[0,1,2,7,8,9,3,4,5,6,12,11,10],[0,1,2,10,11,12,6,5,4,3,9,8,7],[6,12,11,10,2,1,0,5,4,3,9,8,7]],[.pivot 6 true true,.pivot 10 true true,.pivot 7 true true,.pivot 10 true true,.pivot 7 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,none),(5,some (2,false)),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(7,some (3,false)),(8,none),(4,none),(5,some (2,false)),(6,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(1,5),s(1,2),s(3,4),s(4,5),s(6,7),s(0,8),s(1,7),s(4,8),s(2,6),s(0,3)], auxiliaryMarks := [(1,5)]
  leftMarks := [0,2,5,7], rightMarks := [1,3,6,8]
  baseMarks := [0,2,3,5,6,7,9,10,12], baseSeparators := [1,4,8,11] }
private theorem favorable24_geometry : favorable24.checkGeometry = true := by rfl
private theorem favorable24_route : favorable24.payload.check favorable24.cost = true := by rfl
def favorable25 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,10,11,12,6,7,8,9,3,4,5],[s(2,8)],.route false,[2,1,0,12,11,10,9,8,7,6,5,4,3],[[3,4,5,6,7,8,2,1,0,12,11,10,9],[3,9,10,11,12,0,1,2,8,7,6,5,4],[4,3,9,10,11,12,0,1,2,8,7,6,5],[5,4,3,9,10,11,12,0,1,2,8,7,6],[6,7,8,2,1,0,5,4,3,9,10,11,12],[11,10,9,3,4,5,0,1,2,8,7,6,12],[10,9,3,4,5,0,1,2,8,7,6,12,11],[9,3,4,5,0,1,2,8,7,6,12,11,10],[2,1,0,5,4,3,9,8,7,6,12,11,10]],[.pivot 7 false true,.pivot 12 true true,.pivot 12 false true,.pivot 12 false true,.pivot 7 false true,.pivot 12 false false,.pivot 12 true false,.pivot 12 true false,.pivot 7 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(7,some (3,false)),(8,none),(4,some (2,false)),(5,none),(6,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(1,5),s(1,2),s(3,4),s(5,6),s(6,7),s(0,8),s(1,7),s(4,8),s(2,6),s(0,3)], auxiliaryMarks := [(1,5)]
  leftMarks := [0,2,4,7], rightMarks := [1,3,5,8]
  baseMarks := [0,2,3,5,6,8,9,10,12], baseSeparators := [1,4,7,11] }
private theorem favorable25_geometry : favorable25.checkGeometry = true := by rfl
private theorem favorable25_route : favorable25.payload.check favorable25.cost = true := by rfl
def favorable26 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,9,10,11,12,6,7,8,3,4,5],[s(2,11)],.route false,[0,12,11,10,9,8,7,6,5,4,3,2,1],[[1,2,3,4,5,0,12,11,10,9,8,7,6],[1,2,3,4,5,0,12,6,7,8,9,10,11],[1,2,11,10,9,8,7,6,12,0,5,4,3],[3,4,5,0,1,2,11,10,9,8,7,6,12],[9,10,11,2,1,0,5,4,3,8,7,6,12],[11,10,9,2,1,0,5,4,3,8,7,6,12]],[.pivot 8 false true,.pivot 6 true true,.pivot 11 true true,.pivot 9 false true,.pivot 9 false false,.pivot 3 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(6,some (3,false)),(7,none),(8,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(1,7),s(1,2),s(3,4),s(5,6),s(7,8),s(0,8),s(1,6),s(4,8),s(2,5),s(0,3)], auxiliaryMarks := [(1,7)]
  leftMarks := [0,2,4,6], rightMarks := [1,3,5,7]
  baseMarks := [0,2,3,5,6,8,9,11,12], baseSeparators := [1,4,7,10] }
private theorem favorable26_geometry : favorable26.checkGeometry = true := by rfl
private theorem favorable26_route : favorable26.payload.check favorable26.cost = true := by rfl
def favorable27 : MarkedRouteModel := {
  marks := 8, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,9,10,11,6,7,8,3,4,5],[s(2,11)],.route false,[0,1,2,3,4,5,6,7,8,9,10,11],[[0,1,2,11,10,9,8,7,6,5,4,3],[3,4,5,0,1,2,11,10,9,8,7,6],[6,7,8,3,4,5,0,1,2,11,10,9],[2,1,0,5,4,3,8,7,6,11,10,9]],[.pivot 9 true true,.pivot 9 false true,.pivot 9 false true,.pivot 9 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none)], targetMarks := [(0,some (0,false)),(1,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(1,7),s(1,2),s(3,4),s(5,6),s(0,7),s(1,6),s(4,7),s(2,5),s(0,3)], auxiliaryMarks := [(1,7)]
  leftMarks := [0,2,4,6], rightMarks := [1,3,5,7]
  baseMarks := [0,2,3,5,6,8,9,11], baseSeparators := [1,4,7,10] }
private theorem favorable27_geometry : favorable27.checkGeometry = true := by rfl
private theorem favorable27_route : favorable27.payload.check favorable27.cost = true := by rfl
def favorable28 : MarkedRouteModel := {
  marks := 8, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,9,10,11,6,7,8,3,4,5],[s(3,6)],.route false,[2,1,0,11,10,9,8,7,6,5,4,3],[[2,1,0,11,10,9,8,7,6,3,4,5],[2,1,0,5,4,3,6,7,8,9,10,11],[8,7,6,3,4,5,0,1,2,9,10,11],[6,7,8,3,4,5,0,1,2,9,10,11]],[.pivot 3 true true,.pivot 9 true true,.pivot 9 false false,.pivot 3 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none)], targetMarks := [(0,some (0,false)),(1,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(2,4),s(1,2),s(3,4),s(5,6),s(0,7),s(1,6),s(4,7),s(2,5),s(0,3)], auxiliaryMarks := [(2,4)]
  leftMarks := [0,2,4,6], rightMarks := [1,3,5,7]
  baseMarks := [0,2,3,5,6,8,9,11], baseSeparators := [1,4,7,10] }
private theorem favorable28_geometry : favorable28.checkGeometry = true := by rfl
private theorem favorable28_route : favorable28.payload.check favorable28.cost = true := by rfl
def favorable29 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,10,11,12,6,7,8,9,3,4,5],[s(3,7)],.route false,[0,1,2,3,4,5,6,7,8,9,10,11,12],[[4,3,2,1,0,5,6,7,8,9,10,11,12],[4,3,2,1,0,5,6,12,11,10,9,8,7],[2,1,0,5,6,12,11,10,9,8,7,3,4],[2,1,0,5,4,3,7,8,9,10,11,12,6],[6,12,11,10,2,1,0,5,4,3,7,8,9],[3,4,5,0,1,2,10,11,12,6,7,8,9]],[.pivot 5 false false,.pivot 6 true true,.pivot 11 true false,.pivot 9 true true,.pivot 9 false true,.pivot 10 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,none),(5,some (2,false)),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(7,some (3,false)),(8,none),(4,none),(5,some (2,false)),(6,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(2,5),s(1,2),s(3,4),s(4,5),s(6,7),s(0,8),s(1,7),s(4,8),s(2,6),s(0,3)], auxiliaryMarks := [(2,5)]
  leftMarks := [0,2,5,7], rightMarks := [1,3,6,8]
  baseMarks := [0,2,3,5,6,7,9,10,12], baseSeparators := [1,4,8,11] }
private theorem favorable29_geometry : favorable29.checkGeometry = true := by rfl
private theorem favorable29_route : favorable29.payload.check favorable29.cost = true := by rfl
def favorable30 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,9,10,11,12,6,7,8,3,4,5],[s(3,10)],.route false,[2,1,0,12,11,10,9,8,7,6,5,4,3],[[3,4,5,6,7,8,9,2,1,0,12,11,10],[10,3,4,5,6,7,8,9,2,1,0,12,11],[11,10,3,4,5,6,7,8,9,2,1,0,12],[0,1,2,9,8,7,6,5,4,3,10,11,12],[6,7,8,9,2,1,0,5,4,3,10,11,12],[11,10,3,4,5,0,1,2,9,8,7,6,12],[10,3,4,5,0,1,2,9,8,7,6,12,11],[3,4,5,0,1,2,9,8,7,6,12,11,10],[9,2,1,0,5,4,3,8,7,6,12,11,10]],[.pivot 6 false true,.pivot 12 false true,.pivot 12 false true,.pivot 12 false false,.pivot 7 false false,.pivot 12 false false,.pivot 12 true false,.pivot 12 true false,.pivot 7 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(6,none),(7,some (3,false)),(8,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(2,7),s(1,2),s(3,4),s(5,6),s(6,7),s(0,8),s(1,6),s(4,8),s(2,5),s(0,3)], auxiliaryMarks := [(2,7)]
  leftMarks := [0,2,4,7], rightMarks := [1,3,5,8]
  baseMarks := [0,2,3,5,6,8,9,10,12], baseSeparators := [1,4,7,11] }
private theorem favorable30_geometry : favorable30.checkGeometry = true := by rfl
private theorem favorable30_route : favorable30.payload.check favorable30.cost = true := by rfl
def favorable31 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,9,10,11,12,6,7,8,3,4,5],[s(3,11)],.route false,[5,4,3,2,1,0,12,11,10,9,8,7,6],[[5,4,3,2,1,0,12,6,7,8,9,10,11],[2,1,0,12,6,7,8,9,10,11,3,4,5],[5,4,3,11,10,9,2,1,0,12,6,7,8],[5,4,3,8,7,6,12,0,1,2,9,10,11],[11,10,9,2,1,0,5,4,3,8,7,6,12]],[.pivot 6 true true,.pivot 10 true false,.pivot 7 false true,.pivot 10 true true,.pivot 7 false true]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(6,some (3,false)),(7,none),(8,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(2,7),s(1,2),s(3,4),s(5,6),s(7,8),s(0,8),s(1,6),s(4,8),s(2,5),s(0,3)], auxiliaryMarks := [(2,7)]
  leftMarks := [0,2,4,6], rightMarks := [1,3,5,7]
  baseMarks := [0,2,3,5,6,8,9,11,12], baseSeparators := [1,4,7,10] }
private theorem favorable31_geometry : favorable31.checkGeometry = true := by rfl
private theorem favorable31_route : favorable31.payload.check favorable31.cost = true := by rfl
def favorable32 : MarkedRouteModel := {
  marks := 8, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,9,10,11,6,7,8,3,4,5],[s(3,11)],.route false,[0,1,2,3,4,5,6,7,8,9,10,11],[[4,3,2,1,0,5,6,7,8,9,10,11],[2,1,0,5,6,7,8,9,10,11,3,4],[4,3,11,10,9,2,1,0,5,6,7,8],[4,3,8,7,6,5,0,1,2,9,10,11],[6,7,8,3,4,5,0,1,2,9,10,11]],[.pivot 5 false false,.pivot 10 true false,.pivot 7 false true,.pivot 10 true true,.pivot 5 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none)], targetMarks := [(0,some (0,false)),(1,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(2,7),s(1,2),s(3,4),s(5,6),s(0,7),s(1,6),s(4,7),s(2,5),s(0,3)], auxiliaryMarks := [(2,7)]
  leftMarks := [0,2,4,6], rightMarks := [1,3,5,7]
  baseMarks := [0,2,3,5,6,8,9,11], baseSeparators := [1,4,7,10] }
private theorem favorable32_geometry : favorable32.checkGeometry = true := by rfl
private theorem favorable32_route : favorable32.payload.check favorable32.cost = true := by rfl
def favorable33 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,10,11,12,7,8,9,3,4,5,6],[s(4,7)],.route false,[1,0,12,11,10,9,8,7,6,5,4,3,2],[[1,0,12,11,10,2,3,4,5,6,7,8,9],[1,0,12,11,10,2,3,9,8,7,6,5,4],[1,0,12,11,10,2,3,9,8,7,4,5,6],[1,0,6,5,4,7,8,9,3,2,10,11,12],[3,9,8,7,4,5,6,0,1,2,10,11,12],[7,8,9,3,4,5,6,0,1,2,10,11,12]],[.pivot 8 true true,.pivot 6 true true,.pivot 3 true true,.pivot 11 true true,.pivot 9 false false,.pivot 4 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,none),(3,some (1,false)),(4,none),(5,some (2,false)),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(7,some (3,false)),(8,none),(5,some (2,false)),(6,none),(2,none),(3,some (1,false)),(4,none)]
  markedEdges := [s(3,5),s(1,2),s(2,3),s(4,5),s(6,7),s(0,8),s(1,7),s(5,8),s(2,6),s(0,4)], auxiliaryMarks := [(3,5)]
  leftMarks := [0,3,5,7], rightMarks := [1,4,6,8]
  baseMarks := [0,2,3,4,6,7,9,10,12], baseSeparators := [1,5,8,11] }
private theorem favorable33_geometry : favorable33.checkGeometry = true := by rfl
private theorem favorable33_route : favorable33.payload.check favorable33.cost = true := by rfl
def favorable34 : MarkedRouteModel := {
  marks := 10, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13],[0,1,2,11,12,13,7,8,9,10,3,4,5,6],[s(4,8)],.route false,[3,2,1,0,13,12,11,10,9,8,7,6,5,4],[[4,5,6,7,8,9,10,3,2,1,0,13,12,11],[7,6,5,4,8,9,10,3,2,1,0,13,12,11],[0,1,2,3,10,9,8,4,5,6,7,13,12,11],[0,1,2,11,12,13,7,6,5,4,8,9,10,3],[3,10,9,8,4,5,6,0,1,2,11,12,13,7],[7,13,12,11,2,1,0,6,5,4,3,10,9,8]],[.pivot 7 false true,.pivot 4 false false,.pivot 11 false false,.pivot 11 true true,.pivot 7 false true,.pivot 4 false true]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,none),(3,some (1,false)),(4,none),(5,none),(6,some (2,false)),(7,none),(8,some (3,false)),(9,none)], targetMarks := [(0,some (0,false)),(1,none),(8,some (3,false)),(9,none),(5,none),(6,some (2,false)),(7,none),(2,none),(3,some (1,false)),(4,none)]
  markedEdges := [s(3,6),s(1,2),s(2,3),s(4,5),s(5,6),s(7,8),s(0,9),s(1,8),s(5,9),s(2,7),s(0,4)], auxiliaryMarks := [(3,6)]
  leftMarks := [0,3,6,8], rightMarks := [1,4,7,9]
  baseMarks := [0,2,3,4,6,7,8,10,11,13], baseSeparators := [1,5,9,12] }
private theorem favorable34_geometry : favorable34.checkGeometry = true := by rfl
private theorem favorable34_route : favorable34.payload.check favorable34.cost = true := by rfl
def favorable35 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,10,11,12,7,8,9,3,4,5,6],[s(4,10)],.route false,[3,2,1,0,12,11,10,9,8,7,6,5,4],[[4,5,6,7,8,9,3,2,1,0,12,11,10],[10,4,5,6,7,8,9,3,2,1,0,12,11],[11,10,4,5,6,7,8,9,3,2,1,0,12],[0,1,2,3,9,8,7,6,5,4,10,11,12],[7,8,9,3,2,1,0,6,5,4,10,11,12],[11,10,4,5,6,0,1,2,3,9,8,7,12],[10,4,5,6,0,1,2,3,9,8,7,12,11],[4,5,6,0,1,2,3,9,8,7,12,11,10],[2,1,0,6,5,4,3,9,8,7,12,11,10]],[.pivot 7 false true,.pivot 12 false true,.pivot 12 false true,.pivot 12 false false,.pivot 7 false false,.pivot 12 false false,.pivot 12 true false,.pivot 12 true false,.pivot 6 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,none),(3,some (1,false)),(4,none),(5,some (2,false)),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(7,some (3,false)),(8,none),(5,some (2,false)),(6,none),(2,none),(3,some (1,false)),(4,none)]
  markedEdges := [s(3,7),s(1,2),s(2,3),s(4,5),s(6,7),s(0,8),s(1,7),s(5,8),s(2,6),s(0,4)], auxiliaryMarks := [(3,7)]
  leftMarks := [0,3,5,7], rightMarks := [1,4,6,8]
  baseMarks := [0,2,3,4,6,7,9,10,12], baseSeparators := [1,5,8,11] }
private theorem favorable35_geometry : favorable35.checkGeometry = true := by rfl
private theorem favorable35_route : favorable35.payload.check favorable35.cost = true := by rfl
def favorable36 : MarkedRouteModel := {
  marks := 10, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13],[0,1,2,10,11,12,13,7,8,9,3,4,5,6],[s(4,12)],.route false,[3,2,1,0,13,12,11,10,9,8,7,6,5,4],[[4,5,6,7,8,9,3,2,1,0,13,12,11,10],[10,11,12,4,5,6,7,8,9,3,2,1,0,13],[3,9,8,7,6,5,4,12,11,10,2,1,0,13],[3,9,8,7,13,0,1,2,10,11,12,4,5,6],[6,5,4,3,9,8,7,13,0,1,2,10,11,12],[12,11,10,2,1,0,6,5,4,3,9,8,7,13]],[.pivot 8 false true,.pivot 11 false true,.pivot 10 false false,.pivot 10 true true,.pivot 11 false true,.pivot 8 false true]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,none),(3,some (1,false)),(4,none),(5,some (2,false)),(6,none),(7,some (3,false)),(8,none),(9,none)], targetMarks := [(0,some (0,false)),(1,none),(7,some (3,false)),(8,none),(9,none),(5,some (2,false)),(6,none),(2,none),(3,some (1,false)),(4,none)]
  markedEdges := [s(3,8),s(1,2),s(2,3),s(4,5),s(6,7),s(8,9),s(0,9),s(1,7),s(5,9),s(2,6),s(0,4)], auxiliaryMarks := [(3,8)]
  leftMarks := [0,3,5,7], rightMarks := [1,4,6,8]
  baseMarks := [0,2,3,4,6,7,9,10,12,13], baseSeparators := [1,5,8,11] }
private theorem favorable36_geometry : favorable36.checkGeometry = true := by rfl
private theorem favorable36_route : favorable36.payload.check favorable36.cost = true := by rfl
def favorable37 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,10,11,12,7,8,9,3,4,5,6],[s(4,12)],.route false,[3,2,1,0,12,11,10,9,8,7,6,5,4],[[4,5,6,7,8,9,3,2,1,0,12,11,10],[0,1,2,3,9,8,7,6,5,4,12,11,10],[7,8,9,3,2,1,0,6,5,4,12,11,10],[4,5,6,0,1,2,3,9,8,7,12,11,10],[2,1,0,6,5,4,3,9,8,7,12,11,10]],[.pivot 7 false true,.pivot 10 false false,.pivot 7 false false,.pivot 10 false false,.pivot 6 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,none),(3,some (1,false)),(4,none),(5,some (2,false)),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(7,some (3,false)),(8,none),(5,some (2,false)),(6,none),(2,none),(3,some (1,false)),(4,none)]
  markedEdges := [s(3,8),s(1,2),s(2,3),s(4,5),s(6,7),s(0,8),s(1,7),s(5,8),s(2,6),s(0,4)], auxiliaryMarks := [(3,8)]
  leftMarks := [0,3,5,7], rightMarks := [1,4,6,8]
  baseMarks := [0,2,3,4,6,7,9,10,12], baseSeparators := [1,5,8,11] }
private theorem favorable37_geometry : favorable37.checkGeometry = true := by rfl
private theorem favorable37_route : favorable37.payload.check favorable37.cost = true := by rfl
def favorable38 : MarkedRouteModel := {
  marks := 10, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13],[0,1,2,11,12,13,7,8,9,10,3,4,5,6],[s(5,9)],.route false,[2,1,0,13,12,11,10,9,8,7,6,5,4,3],[[2,1,0,13,12,11,10,3,4,5,6,7,8,9],[2,1,0,13,12,11,10,3,4,5,9,8,7,6],[2,1,0,6,7,8,9,5,4,3,10,11,12,13],[10,3,4,5,9,8,7,6,0,1,2,11,12,13],[5,4,3,10,9,8,7,6,0,1,2,11,12,13],[7,8,9,10,3,4,5,6,0,1,2,11,12,13]],[.pivot 7 true true,.pivot 4 true true,.pivot 11 true true,.pivot 11 false false,.pivot 4 false false,.pivot 7 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,none),(5,some (2,false)),(6,none),(7,none),(8,some (3,false)),(9,none)], targetMarks := [(0,some (0,false)),(1,none),(8,some (3,false)),(9,none),(5,some (2,false)),(6,none),(7,none),(2,some (1,false)),(3,none),(4,none)]
  markedEdges := [s(3,6),s(1,2),s(3,4),s(4,5),s(6,7),s(7,8),s(0,9),s(1,8),s(5,9),s(2,7),s(0,4)], auxiliaryMarks := [(3,6)]
  leftMarks := [0,2,5,8], rightMarks := [1,3,6,9]
  baseMarks := [0,2,3,5,6,7,9,10,11,13], baseSeparators := [1,4,8,12] }
private theorem favorable38_geometry : favorable38.checkGeometry = true := by rfl
private theorem favorable38_route : favorable38.payload.check favorable38.cost = true := by rfl
def favorable39 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,10,11,12,7,8,9,3,4,5,6],[s(5,9)],.route false,[0,1,2,3,4,5,6,7,8,9,10,11,12],[[5,4,3,2,1,0,6,7,8,9,10,11,12],[8,7,6,0,1,2,3,4,5,9,10,11,12],[6,0,1,2,3,4,5,9,10,11,12,7,8],[6,0,1,2,3,4,5,9,8,7,12,11,10],[3,4,5,9,8,7,12,11,10,2,1,0,6],[5,4,3,9,8,7,12,11,10,2,1,0,6]],[.pivot 6 false false,.pivot 9 false false,.pivot 11 true false,.pivot 5 true true,.pivot 9 true false,.pivot 3 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,none),(5,some (2,false)),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(7,some (3,false)),(8,none),(5,some (2,false)),(6,none),(2,some (1,false)),(3,none),(4,none)]
  markedEdges := [s(3,6),s(1,2),s(3,4),s(4,5),s(6,7),s(0,8),s(1,7),s(5,8),s(2,6),s(0,4)], auxiliaryMarks := [(3,6)]
  leftMarks := [0,2,5,7], rightMarks := [1,3,6,8]
  baseMarks := [0,2,3,5,6,7,9,10,12], baseSeparators := [1,4,8,11] }
private theorem favorable39_geometry : favorable39.checkGeometry = true := by rfl
private theorem favorable39_route : favorable39.payload.check favorable39.cost = true := by rfl
def favorable40 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,10,11,12,7,8,9,3,4,5,6],[s(5,10)],.route false,[0,1,2,3,4,5,6,7,8,9,10,11,12],[[5,4,3,2,1,0,6,7,8,9,10,11,12],[9,8,7,6,0,1,2,3,4,5,10,11,12],[2,1,0,6,7,8,9,3,4,5,10,11,12],[5,4,3,9,8,7,6,0,1,2,10,11,12],[7,8,9,3,4,5,6,0,1,2,10,11,12]],[.pivot 6 false false,.pivot 10 false false,.pivot 7 false false,.pivot 10 false false,.pivot 6 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,none),(5,some (2,false)),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(7,some (3,false)),(8,none),(5,some (2,false)),(6,none),(2,some (1,false)),(3,none),(4,none)]
  markedEdges := [s(3,7),s(1,2),s(3,4),s(4,5),s(6,7),s(0,8),s(1,7),s(5,8),s(2,6),s(0,4)], auxiliaryMarks := [(3,7)]
  leftMarks := [0,2,5,7], rightMarks := [1,3,6,8]
  baseMarks := [0,2,3,5,6,7,9,10,12], baseSeparators := [1,4,8,11] }
private theorem favorable40_geometry : favorable40.checkGeometry = true := by rfl
private theorem favorable40_route : favorable40.payload.check favorable40.cost = true := by rfl
def favorable41 : MarkedRouteModel := {
  marks := 10, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13],[0,1,2,10,11,12,13,7,8,9,3,4,5,6],[s(5,11)],.route false,[0,1,2,3,4,5,6,7,8,9,10,11,12,13],[[5,4,3,2,1,0,6,7,8,9,10,11,12,13],[10,9,8,7,6,0,1,2,3,4,5,11,12,13],[6,0,1,2,3,4,5,11,12,13,7,8,9,10],[3,4,5,11,12,13,7,8,9,10,2,1,0,6],[3,4,5,6,0,1,2,10,9,8,7,13,12,11],[10,2,1,0,6,5,4,3,9,8,7,13,12,11]],[.pivot 6 false false,.pivot 11 false false,.pivot 10 true false,.pivot 10 true false,.pivot 11 true true,.pivot 8 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,none),(5,some (2,false)),(6,none),(7,none),(8,some (3,false)),(9,none)], targetMarks := [(0,some (0,false)),(1,none),(7,none),(8,some (3,false)),(9,none),(5,some (2,false)),(6,none),(2,some (1,false)),(3,none),(4,none)]
  markedEdges := [s(3,8),s(1,2),s(3,4),s(4,5),s(6,7),s(7,8),s(0,9),s(1,7),s(5,9),s(2,6),s(0,4)], auxiliaryMarks := [(3,8)]
  leftMarks := [0,2,5,8], rightMarks := [1,3,6,9]
  baseMarks := [0,2,3,5,6,7,9,10,11,13], baseSeparators := [1,4,8,12] }
private theorem favorable41_geometry : favorable41.checkGeometry = true := by rfl
private theorem favorable41_route : favorable41.payload.check favorable41.cost = true := by rfl
def favorable42 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,10,11,12,7,8,9,3,4,5,6],[s(5,12)],.route false,[0,1,2,3,4,5,6,7,8,9,10,11,12],[[5,4,3,2,1,0,6,7,8,9,10,11,12],[11,10,9,8,7,6,0,1,2,3,4,5,12],[10,9,8,7,6,0,1,2,3,4,5,12,11],[9,8,7,6,0,1,2,3,4,5,12,11,10],[2,1,0,6,7,8,9,3,4,5,12,11,10],[10,2,1,0,6,7,8,9,3,4,5,12,11],[11,10,2,1,0,6,7,8,9,3,4,5,12],[5,4,3,9,8,7,6,0,1,2,10,11,12],[7,8,9,3,4,5,6,0,1,2,10,11,12]],[.pivot 6 false false,.pivot 12 false false,.pivot 12 true false,.pivot 12 true false,.pivot 7 false false,.pivot 12 false true,.pivot 12 false true,.pivot 12 false false,.pivot 6 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,none),(5,some (2,false)),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(7,some (3,false)),(8,none),(5,some (2,false)),(6,none),(2,some (1,false)),(3,none),(4,none)]
  markedEdges := [s(3,8),s(1,2),s(3,4),s(4,5),s(6,7),s(0,8),s(1,7),s(5,8),s(2,6),s(0,4)], auxiliaryMarks := [(3,8)]
  leftMarks := [0,2,5,7], rightMarks := [1,3,6,8]
  baseMarks := [0,2,3,5,6,7,9,10,12], baseSeparators := [1,4,8,11] }
private theorem favorable42_geometry : favorable42.checkGeometry = true := by rfl
private theorem favorable42_route : favorable42.payload.check favorable42.cost = true := by rfl
def favorable43 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,10,11,12,6,7,8,9,3,4,5],[s(5,8)],.route false,[2,1,0,12,11,10,9,8,7,6,5,4,3],[[3,4,5,6,7,8,9,10,2,1,0,12,11],[8,7,6,5,4,3,9,10,2,1,0,12,11],[6,7,8,5,4,3,9,10,2,1,0,12,11],[0,1,2,10,9,3,4,5,8,7,6,12,11],[0,1,2,10,11,12,6,7,8,5,4,3,9],[8,7,6,12,11,10,2,1,0,5,4,3,9]],[.pivot 5 false true,.pivot 6 false false,.pivot 3 false false,.pivot 11 false false,.pivot 9 true true,.pivot 9 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(7,some (3,false)),(8,none),(4,some (2,false)),(5,none),(6,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(3,5),s(1,2),s(3,4),s(5,6),s(6,7),s(0,8),s(1,7),s(4,8),s(2,6),s(0,3)], auxiliaryMarks := [(3,5)]
  leftMarks := [0,2,4,7], rightMarks := [1,3,5,8]
  baseMarks := [0,2,3,5,6,8,9,10,12], baseSeparators := [1,4,7,11] }
private theorem favorable43_geometry : favorable43.checkGeometry = true := by rfl
private theorem favorable43_route : favorable43.payload.check favorable43.cost = true := by rfl
def favorable44 : MarkedRouteModel := {
  marks := 8, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,9,10,11,6,7,8,3,4,5],[s(5,8)],.route false,[5,4,3,2,1,0,11,10,9,8,7,6],[[6,7,8,5,4,3,2,1,0,11,10,9],[0,1,2,3,4,5,8,7,6,11,10,9],[0,1,2,9,10,11,6,7,8,5,4,3],[3,4,5,0,1,2,9,10,11,6,7,8]],[.pivot 9 false true,.pivot 9 false false,.pivot 9 true true,.pivot 9 false true]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none)], targetMarks := [(0,some (0,false)),(1,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(3,5),s(1,2),s(3,4),s(5,6),s(0,7),s(1,6),s(4,7),s(2,5),s(0,3)], auxiliaryMarks := [(3,5)]
  leftMarks := [0,2,4,6], rightMarks := [1,3,5,7]
  baseMarks := [0,2,3,5,6,8,9,11], baseSeparators := [1,4,7,10] }
private theorem favorable44_geometry : favorable44.checkGeometry = true := by rfl
private theorem favorable44_route : favorable44.payload.check favorable44.cost = true := by rfl
def favorable45 : MarkedRouteModel := {
  marks := 8, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,9,10,11,6,7,8,3,4,5],[s(5,9)],.route false,[3,2,1,0,11,10,9,8,7,6,5,4],[[4,5,6,7,8,3,2,1,0,11,10,9],[4,5,9,10,11,0,1,2,3,8,7,6],[0,1,2,3,8,7,6,11,10,9,5,4],[4,5,0,1,2,3,8,7,6,11,10,9],[2,1,0,5,4,3,8,7,6,11,10,9]],[.pivot 7 false true,.pivot 10 true true,.pivot 7 true false,.pivot 10 false true,.pivot 5 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none)], targetMarks := [(0,some (0,false)),(1,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(3,6),s(1,2),s(3,4),s(5,6),s(0,7),s(1,6),s(4,7),s(2,5),s(0,3)], auxiliaryMarks := [(3,6)]
  leftMarks := [0,2,4,6], rightMarks := [1,3,5,7]
  baseMarks := [0,2,3,5,6,8,9,11], baseSeparators := [1,4,7,10] }
private theorem favorable45_geometry : favorable45.checkGeometry = true := by rfl
private theorem favorable45_route : favorable45.payload.check favorable45.cost = true := by rfl
def favorable46 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,9,10,11,12,6,7,8,3,4,5],[s(5,10)],.route false,[2,1,0,12,11,10,9,8,7,6,5,4,3],[[3,4,5,6,7,8,9,2,1,0,12,11,10],[3,4,5,10,11,12,0,1,2,9,8,7,6],[0,1,2,9,8,7,6,12,11,10,5,4,3],[3,4,5,0,1,2,9,8,7,6,12,11,10],[9,2,1,0,5,4,3,8,7,6,12,11,10]],[.pivot 6 false true,.pivot 10 true true,.pivot 7 true false,.pivot 10 false true,.pivot 7 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(6,none),(7,some (3,false)),(8,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(3,7),s(1,2),s(3,4),s(5,6),s(6,7),s(0,8),s(1,6),s(4,8),s(2,5),s(0,3)], auxiliaryMarks := [(3,7)]
  leftMarks := [0,2,4,7], rightMarks := [1,3,5,8]
  baseMarks := [0,2,3,5,6,8,9,10,12], baseSeparators := [1,4,7,11] }
private theorem favorable46_geometry : favorable46.checkGeometry = true := by rfl
private theorem favorable46_route : favorable46.payload.check favorable46.cost = true := by rfl
def favorable47 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,9,10,11,12,6,7,8,3,4,5],[s(5,11)],.route false,[5,4,3,2,1,0,12,11,10,9,8,7,6],[[6,7,8,9,10,11,5,4,3,2,1,0,12],[6,12,0,1,2,3,4,5,11,10,9,8,7],[7,6,12,0,1,2,3,4,5,11,10,9,8],[8,7,6,12,0,1,2,3,4,5,11,10,9],[2,1,0,12,6,7,8,3,4,5,11,10,9],[9,2,1,0,12,6,7,8,3,4,5,11,10],[10,9,2,1,0,12,6,7,8,3,4,5,11],[5,4,3,8,7,6,12,0,1,2,9,10,11],[11,10,9,2,1,0,5,4,3,8,7,6,12]],[.pivot 7 false true,.pivot 12 true true,.pivot 12 false true,.pivot 12 false true,.pivot 7 false false,.pivot 12 false true,.pivot 12 false true,.pivot 12 false false,.pivot 7 false true]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(6,some (3,false)),(7,none),(8,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(3,7),s(1,2),s(3,4),s(5,6),s(7,8),s(0,8),s(1,6),s(4,8),s(2,5),s(0,3)], auxiliaryMarks := [(3,7)]
  leftMarks := [0,2,4,6], rightMarks := [1,3,5,7]
  baseMarks := [0,2,3,5,6,8,9,11,12], baseSeparators := [1,4,7,10] }
private theorem favorable47_geometry : favorable47.checkGeometry = true := by rfl
private theorem favorable47_route : favorable47.payload.check favorable47.cost = true := by rfl
def favorable48 : MarkedRouteModel := {
  marks := 8, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,9,10,11,6,7,8,3,4,5],[s(6,9)],.route false,[5,4,3,2,1,0,11,10,9,8,7,6],[[5,4,3,2,1,0,11,10,9,6,7,8],[2,1,0,11,10,9,6,7,8,3,4,5],[2,1,0,5,4,3,8,7,6,9,10,11],[6,7,8,3,4,5,0,1,2,9,10,11]],[.pivot 3 true true,.pivot 9 true false,.pivot 9 true true,.pivot 9 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none)], targetMarks := [(0,some (0,false)),(1,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(4,6),s(1,2),s(3,4),s(5,6),s(0,7),s(1,6),s(4,7),s(2,5),s(0,3)], auxiliaryMarks := [(4,6)]
  leftMarks := [0,2,4,6], rightMarks := [1,3,5,7]
  baseMarks := [0,2,3,5,6,8,9,11], baseSeparators := [1,4,7,10] }
private theorem favorable48_geometry : favorable48.checkGeometry = true := by rfl
private theorem favorable48_route : favorable48.payload.check favorable48.cost = true := by rfl
def favorable49 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,9,10,11,12,6,7,8,3,4,5],[s(6,10)],.route false,[0,12,11,10,9,8,7,6,5,4,3,2,1],[[1,2,3,4,5,0,12,11,10,9,8,7,6],[1,2,3,4,5,0,12,11,10,6,7,8,9],[1,2,9,8,7,6,10,11,12,0,5,4,3],[3,4,5,0,1,2,9,8,7,6,10,11,12],[9,2,1,0,5,4,3,8,7,6,10,11,12],[6,7,8,3,4,5,0,1,2,9,10,11,12]],[.pivot 8 false true,.pivot 4 true true,.pivot 11 true true,.pivot 9 false true,.pivot 7 false false,.pivot 10 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(6,none),(7,some (3,false)),(8,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(4,7),s(1,2),s(3,4),s(5,6),s(6,7),s(0,8),s(1,6),s(4,8),s(2,5),s(0,3)], auxiliaryMarks := [(4,7)]
  leftMarks := [0,2,4,7], rightMarks := [1,3,5,8]
  baseMarks := [0,2,3,5,6,8,9,10,12], baseSeparators := [1,4,7,11] }
private theorem favorable49_geometry : favorable49.checkGeometry = true := by rfl
private theorem favorable49_route : favorable49.payload.check favorable49.cost = true := by rfl
def favorable50 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,10,11,12,6,7,8,9,3,4,5],[s(7,10)],.route false,[0,1,2,3,4,5,6,7,8,9,10,11,12],[[4,3,2,1,0,5,6,7,8,9,10,11,12],[4,3,2,1,0,5,6,12,11,10,9,8,7],[4,3,2,1,0,5,6,12,11,10,7,8,9],[2,1,0,5,6,12,11,10,7,8,9,3,4],[2,1,0,5,4,3,9,8,7,10,11,12,6],[6,12,11,10,2,1,0,5,4,3,9,8,7]],[.pivot 5 false false,.pivot 6 true true,.pivot 3 true true,.pivot 11 true false,.pivot 9 true true,.pivot 9 false true]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,none),(5,some (2,false)),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(7,some (3,false)),(8,none),(4,none),(5,some (2,false)),(6,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(5,7),s(1,2),s(3,4),s(4,5),s(6,7),s(0,8),s(1,7),s(4,8),s(2,6),s(0,3)], auxiliaryMarks := [(5,7)]
  leftMarks := [0,2,5,7], rightMarks := [1,3,6,8]
  baseMarks := [0,2,3,5,6,7,9,10,12], baseSeparators := [1,4,8,11] }
private theorem favorable50_geometry : favorable50.checkGeometry = true := by rfl
private theorem favorable50_route : favorable50.payload.check favorable50.cost = true := by rfl
def favorable51 : MarkedRouteModel := {
  marks := 10, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13],[0,1,2,10,11,12,13,6,7,8,9,3,4,5],[s(7,11)],.route false,[0,1,2,3,4,5,6,7,8,9,10,11,12,13],[[0,1,2,3,4,5,6,13,12,11,10,9,8,7],[0,1,2,3,4,5,6,13,12,11,7,8,9,10],[0,1,2,10,9,8,7,11,12,13,6,5,4,3],[3,4,5,0,1,2,10,9,8,7,11,12,13,6],[6,13,12,11,7,8,9,3,4,5,0,1,2,10],[10,2,1,0,5,4,3,9,8,7,6,13,12,11]],[.pivot 7 true true,.pivot 4 true true,.pivot 11 true true,.pivot 11 false true,.pivot 7 false true,.pivot 4 false true]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,none),(5,some (2,false)),(6,none),(7,none),(8,some (3,false)),(9,none)], targetMarks := [(0,some (0,false)),(1,none),(7,none),(8,some (3,false)),(9,none),(4,none),(5,some (2,false)),(6,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(5,8),s(1,2),s(3,4),s(4,5),s(6,7),s(7,8),s(0,9),s(1,7),s(4,9),s(2,6),s(0,3)], auxiliaryMarks := [(5,8)]
  leftMarks := [0,2,5,8], rightMarks := [1,3,6,9]
  baseMarks := [0,2,3,5,6,7,9,10,11,13], baseSeparators := [1,4,8,12] }
private theorem favorable51_geometry : favorable51.checkGeometry = true := by rfl
private theorem favorable51_route : favorable51.payload.check favorable51.cost = true := by rfl
def favorable52 : MarkedRouteModel := {
  marks := 10, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13],[0,1,2,10,11,12,13,6,7,8,9,3,4,5],[s(8,12)],.route false,[5,4,3,2,1,0,13,12,11,10,9,8,7,6],[[5,4,3,2,1,0,13,6,7,8,9,10,11,12],[5,4,3,2,1,0,13,6,7,8,12,11,10,9],[2,1,0,13,6,7,8,12,11,10,9,3,4,5],[2,1,0,5,4,3,9,10,11,12,8,7,6,13],[9,3,4,5,0,1,2,10,11,12,8,7,6,13],[12,11,10,2,1,0,5,4,3,9,8,7,6,13]],[.pivot 7 true true,.pivot 4 true true,.pivot 11 true false,.pivot 11 true true,.pivot 7 false false,.pivot 10 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,none),(7,some (3,false)),(8,none),(9,none)], targetMarks := [(0,some (0,false)),(1,none),(7,some (3,false)),(8,none),(9,none),(4,some (2,false)),(5,none),(6,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(5,8),s(1,2),s(3,4),s(5,6),s(6,7),s(8,9),s(0,9),s(1,7),s(4,9),s(2,6),s(0,3)], auxiliaryMarks := [(5,8)]
  leftMarks := [0,2,4,7], rightMarks := [1,3,5,8]
  baseMarks := [0,2,3,5,6,8,9,10,12,13], baseSeparators := [1,4,7,11] }
private theorem favorable52_geometry : favorable52.checkGeometry = true := by rfl
private theorem favorable52_route : favorable52.payload.check favorable52.cost = true := by rfl
def favorable53 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,10,11,12,6,7,8,9,3,4,5],[s(8,12)],.route false,[0,1,2,3,4,5,6,7,8,9,10,11,12],[[4,3,2,1,0,5,6,7,8,9,10,11,12],[4,3,2,1,0,5,6,7,8,12,11,10,9],[2,1,0,5,6,7,8,12,11,10,9,3,4],[2,1,0,5,4,3,9,10,11,12,8,7,6],[6,7,8,12,11,10,2,1,0,5,4,3,9],[8,7,6,12,11,10,2,1,0,5,4,3,9]],[.pivot 5 false false,.pivot 4 true true,.pivot 11 true false,.pivot 9 true true,.pivot 7 false true,.pivot 3 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,none),(7,some (3,false)),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(7,some (3,false)),(8,none),(4,some (2,false)),(5,none),(6,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(5,8),s(1,2),s(3,4),s(5,6),s(6,7),s(0,8),s(1,7),s(4,8),s(2,6),s(0,3)], auxiliaryMarks := [(5,8)]
  leftMarks := [0,2,4,7], rightMarks := [1,3,5,8]
  baseMarks := [0,2,3,5,6,8,9,10,12], baseSeparators := [1,4,7,11] }
private theorem favorable53_geometry : favorable53.checkGeometry = true := by rfl
private theorem favorable53_route : favorable53.payload.check favorable53.cost = true := by rfl
def favorable54 : MarkedRouteModel := {
  marks := 9, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,9,10,11,12,6,7,8,3,4,5],[s(8,11)],.route false,[0,12,11,10,9,8,7,6,5,4,3,2,1],[[1,2,3,4,5,0,12,11,10,9,8,7,6],[1,2,3,4,5,0,12,6,7,8,9,10,11],[1,2,3,4,5,0,12,6,7,8,11,10,9],[1,2,9,10,11,8,7,6,12,0,5,4,3],[3,4,5,0,1,2,9,10,11,8,7,6,12],[11,10,9,2,1,0,5,4,3,8,7,6,12]],[.pivot 8 false true,.pivot 6 true true,.pivot 3 true true,.pivot 11 true true,.pivot 9 false true,.pivot 9 false false]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none),(8,none)], targetMarks := [(0,some (0,false)),(1,none),(6,some (3,false)),(7,none),(8,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(5,7),s(1,2),s(3,4),s(5,6),s(7,8),s(0,8),s(1,6),s(4,8),s(2,5),s(0,3)], auxiliaryMarks := [(5,7)]
  leftMarks := [0,2,4,6], rightMarks := [1,3,5,7]
  baseMarks := [0,2,3,5,6,8,9,11,12], baseSeparators := [1,4,7,10] }
private theorem favorable54_geometry : favorable54.checkGeometry = true := by rfl
private theorem favorable54_route : favorable54.payload.check favorable54.cost = true := by rfl
def favorable55 : MarkedRouteModel := {
  marks := 8, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,9,10,11,6,7,8,3,4,5],[s(8,11)],.route false,[0,1,2,3,4,5,6,7,8,9,10,11],[[0,1,2,3,4,5,6,7,8,11,10,9],[0,1,2,9,10,11,8,7,6,5,4,3],[3,4,5,0,1,2,9,10,11,8,7,6],[6,7,8,3,4,5,0,1,2,9,10,11]],[.pivot 3 true true,.pivot 9 true true,.pivot 9 false true,.pivot 9 false true]⟩
  sourceMarks := [(0,some (0,false)),(1,none),(2,some (1,false)),(3,none),(4,some (2,false)),(5,none),(6,some (3,false)),(7,none)], targetMarks := [(0,some (0,false)),(1,none),(6,some (3,false)),(7,none),(4,some (2,false)),(5,none),(2,some (1,false)),(3,none)]
  markedEdges := [s(5,7),s(1,2),s(3,4),s(5,6),s(0,7),s(1,6),s(4,7),s(2,5),s(0,3)], auxiliaryMarks := [(5,7)]
  leftMarks := [0,2,4,6], rightMarks := [1,3,5,7]
  baseMarks := [0,2,3,5,6,8,9,11], baseSeparators := [1,4,7,10] }
private theorem favorable55_geometry : favorable55.checkGeometry = true := by rfl
private theorem favorable55_route : favorable55.payload.check favorable55.cost = true := by rfl
def growth0_last : MarkedRouteModel := {
  marks := 11, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[0,1,2,3,4,12,13,14,9,10,11,5,6,7,8],[s(1,4),s(6,3)],.route false,[0,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[[1,2,3,4,5,6,7,8,0,14,13,12,11,10,9],[3,2,1,4,5,6,7,8,0,14,13,12,11,10,9],[5,4,1,2,3,6,7,8,0,14,13,12,11,10,9],[9,10,11,5,4,1,2,3,6,7,8,0,14,13,12],[0,8,7,6,3,2,1,4,5,11,10,9,14,13,12],[0,8,7,6,3,2,1,4,12,13,14,9,10,11,5],[0,8,7,6,5,11,10,9,14,13,12,4,1,2,3],[3,2,1,0,8,7,6,5,11,10,9,14,13,12,4]],[.pivot 7 false true,.pivot 3 false false,.pivot 5 false false,.pivot 12 false true,.pivot 12 false false,.pivot 7 true true,.pivot 11 true true,.pivot 12 false true]⟩
  sourceMarks := [(0,none),(1,some (0,false)),(2,none),(3,none),(4,none),(5,some (1,false)),(6,none),(7,some (2,false)),(8,none),(9,some (3,false)),(10,none)], targetMarks := [(0,none),(1,some (0,false)),(2,none),(3,none),(9,some (3,false)),(10,none),(7,some (2,false)),(8,none),(4,none),(5,some (1,false)),(6,none)]
  markedEdges := [s(1,3),s(2,5),s(0,1),s(2,3),s(3,4),s(4,5),s(6,7),s(8,9),s(0,10),s(3,9),s(7,10),s(4,8),s(0,6)], auxiliaryMarks := [(1,3),(5,2)]
  leftMarks := [1,5,7,9], rightMarks := [2,6,8,10]
  baseMarks := [0,1,3,4,5,6,8,9,11,12,14], baseSeparators := [2,7,10,13] }
private theorem growth0_last_geometry : growth0_last.checkGeometry = true := by rfl
private theorem growth0_last_route : growth0_last.payload.check growth0_last.cost = true := by rfl
def growth0_inside : MarkedRouteModel := {
  marks := 12, gaps := 5, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[0,1,2,3,4,5,6,14,15,16,11,12,13,7,8,9,10],[s(1,4),s(8,3)],.route false,[0,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[[1,2,3,4,5,6,7,8,9,10,0,16,15,14,13,12,11],[3,2,1,4,5,6,7,8,9,10,0,16,15,14,13,12,11],[7,6,5,4,1,2,3,8,9,10,0,16,15,14,13,12,11],[11,12,13,7,6,5,4,1,2,3,8,9,10,0,16,15,14],[0,10,9,8,3,2,1,4,5,6,7,13,12,11,16,15,14],[0,10,9,8,3,2,1,4,5,6,14,15,16,11,12,13,7],[0,10,9,8,7,13,12,11,16,15,14,6,5,4,1,2,3],[3,2,1,0,10,9,8,7,13,12,11,16,15,14,6,5,4]],[.pivot 7 false true,.pivot 3 false false,.pivot 7 false false,.pivot 14 false true,.pivot 14 false false,.pivot 7 true true,.pivot 13 true true,.pivot 14 false true]⟩
  sourceMarks := [(0,none),(1,some (0,false)),(2,none),(3,some (1,false)),(4,none),(5,none),(6,some (2,false)),(7,none),(8,some (3,false)),(9,none),(10,some (4,false)),(11,none)], targetMarks := [(0,none),(1,some (0,false)),(2,none),(3,some (1,false)),(4,none),(10,some (4,false)),(11,none),(8,some (3,false)),(9,none),(5,none),(6,some (2,false)),(7,none)]
  markedEdges := [s(1,3),s(2,6),s(0,1),s(2,3),s(4,5),s(5,6),s(7,8),s(9,10),s(0,11),s(4,10),s(8,11),s(5,9),s(0,7)], auxiliaryMarks := [(1,3),(6,2)]
  leftMarks := [1,3,6,8,10], rightMarks := [2,4,7,9,11]
  baseMarks := [0,1,3,4,6,7,8,10,11,13,14,16], baseSeparators := [2,5,9,12,15] }
private theorem growth0_inside_geometry : growth0_inside.checkGeometry = true := by rfl
private theorem growth0_inside_route : growth0_inside.payload.check growth0_inside.cost = true := by rfl
def growth1_last : MarkedRouteModel := {
  marks := 11, gaps := 4, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[0,1,2,3,12,13,14,9,10,11,4,5,6,7,8],[s(1,7),s(5,8)],.route false,[4,3,2,1,0,14,13,12,11,10,9,8,7,6,5],[[4,3,2,1,0,14,13,12,11,10,9,8,5,6,7],[0,14,13,12,11,10,9,8,5,6,7,1,2,3,4],[4,3,2,1,7,6,5,8,0,14,13,12,11,10,9],[9,10,11,4,3,2,1,7,6,5,8,0,14,13,12],[0,8,5,6,7,1,2,3,4,11,10,9,14,13,12],[7,6,5,8,0,1,2,3,4,11,10,9,14,13,12],[5,6,7,8,0,1,2,3,4,11,10,9,14,13,12],[3,2,1,0,8,7,6,5,4,11,10,9,14,13,12]],[.pivot 3 true true,.pivot 11 true false,.pivot 7 false true,.pivot 12 false true,.pivot 12 false false,.pivot 5 false false,.pivot 3 false false,.pivot 8 false false]⟩
  sourceMarks := [(0,none),(1,some (0,false)),(2,none),(3,none),(4,some (1,false)),(5,none),(6,none),(7,some (2,false)),(8,none),(9,some (3,false)),(10,none)], targetMarks := [(0,none),(1,some (0,false)),(2,none),(9,some (3,false)),(10,none),(7,some (2,false)),(8,none),(3,none),(4,some (1,false)),(5,none),(6,none)]
  markedEdges := [s(1,5),s(4,6),s(0,1),s(2,3),s(3,4),s(5,6),s(6,7),s(8,9),s(0,10),s(2,9),s(7,10),s(3,8),s(0,6)], auxiliaryMarks := [(1,5),(4,6)]
  leftMarks := [1,4,7,9], rightMarks := [2,5,8,10]
  baseMarks := [0,1,3,4,5,7,8,9,11,12,14], baseSeparators := [2,6,10,13] }
private theorem growth1_last_geometry : growth1_last.checkGeometry = true := by rfl
private theorem growth1_last_route : growth1_last.payload.check growth1_last.cost = true := by rfl
def growth1_inside : MarkedRouteModel := {
  marks := 12, gaps := 5, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[0,1,2,3,14,15,16,11,12,13,4,5,6,7,8,9,10],[s(1,7),s(5,8)],.route false,[4,3,2,1,0,16,15,14,13,12,11,10,9,8,7,6,5],[[4,3,2,1,0,16,15,14,13,12,11,10,9,8,5,6,7],[0,16,15,14,13,12,11,10,9,8,5,6,7,1,2,3,4],[4,3,2,1,7,6,5,8,9,10,0,16,15,14,13,12,11],[11,12,13,4,3,2,1,7,6,5,8,9,10,0,16,15,14],[0,10,9,8,5,6,7,1,2,3,4,13,12,11,16,15,14],[7,6,5,8,9,10,0,1,2,3,4,13,12,11,16,15,14],[5,6,7,8,9,10,0,1,2,3,4,13,12,11,16,15,14],[3,2,1,0,10,9,8,7,6,5,4,13,12,11,16,15,14]],[.pivot 3 true true,.pivot 13 true false,.pivot 7 false true,.pivot 14 false true,.pivot 14 false false,.pivot 7 false false,.pivot 3 false false,.pivot 10 false false]⟩
  sourceMarks := [(0,none),(1,some (0,false)),(2,none),(3,none),(4,some (1,false)),(5,none),(6,some (2,false)),(7,none),(8,some (3,false)),(9,none),(10,some (4,false)),(11,none)], targetMarks := [(0,none),(1,some (0,false)),(2,none),(10,some (4,false)),(11,none),(8,some (3,false)),(9,none),(3,none),(4,some (1,false)),(5,none),(6,some (2,false)),(7,none)]
  markedEdges := [s(1,5),s(4,6),s(0,1),s(2,3),s(3,4),s(5,6),s(7,8),s(9,10),s(0,11),s(2,10),s(8,11),s(3,9),s(0,7)], auxiliaryMarks := [(1,5),(4,6)]
  leftMarks := [1,4,6,8,10], rightMarks := [2,5,7,9,11]
  baseMarks := [0,1,3,4,5,7,8,10,11,13,14,16], baseSeparators := [2,6,9,12,15] }
private theorem growth1_inside_geometry : growth1_inside.checkGeometry = true := by rfl
private theorem growth1_inside_route : growth1_inside.payload.check growth1_inside.cost = true := by rfl
def growth2_inside : MarkedRouteModel := {
  marks := 12, gaps := 5, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[0,1,2,3,14,15,16,8,9,10,11,12,13,4,5,6,7],[s(1,10),s(5,11)],.route false,[0,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[[1,2,3,4,5,6,7,0,16,15,14,13,12,11,10,9,8],[8,9,10,1,2,3,4,5,6,7,0,16,15,14,13,12,11],[0,7,6,5,4,3,2,1,10,9,8,16,15,14,13,12,11],[0,7,6,5,11,12,13,14,15,16,8,9,10,1,2,3,4],[4,3,2,1,0,7,6,5,11,12,13,14,15,16,8,9,10],[10,9,8,16,15,14,13,4,3,2,1,0,7,6,5,11,12],[5,6,7,0,1,2,3,4,13,14,15,16,8,9,10,11,12],[3,2,1,0,7,6,5,4,13,14,15,16,8,9,10,11,12],[12,11,10,9,8,16,15,14,3,2,1,0,7,6,5,4,13]],[.pivot 10 false true,.pivot 14 false true,.pivot 11 false false,.pivot 13 true true,.pivot 13 false true,.pivot 10 false true,.pivot 15 false false,.pivot 7 false false,.pivot 9 false true]⟩
  sourceMarks := [(0,none),(1,some (0,false)),(2,none),(3,none),(4,some (1,false)),(5,none),(6,some (2,false)),(7,none),(8,some (3,false)),(9,none),(10,some (4,false)),(11,none)], targetMarks := [(0,none),(1,some (0,false)),(2,none),(10,some (4,false)),(11,none),(6,some (2,false)),(7,none),(8,some (3,false)),(9,none),(3,none),(4,some (1,false)),(5,none)]
  markedEdges := [s(1,7),s(4,8),s(0,1),s(2,3),s(3,4),s(5,6),s(7,8),s(9,10),s(0,11),s(2,10),s(6,11),s(3,9),s(0,5)], auxiliaryMarks := [(1,7),(4,8)]
  leftMarks := [1,4,6,8,10], rightMarks := [2,5,7,9,11]
  baseMarks := [0,1,3,4,5,7,8,10,11,13,14,16], baseSeparators := [2,6,9,12,15] }
private theorem growth2_inside_geometry : growth2_inside.checkGeometry = true := by rfl
private theorem growth2_inside_route : growth2_inside.payload.check growth2_inside.cost = true := by rfl
def growth3_inside : MarkedRouteModel := {
  marks := 12, gaps := 5, cost := 4, enough := by decide
  payload := ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],[0,1,2,3,11,12,13,14,15,16,8,9,10,4,5,6,7],[s(1,14),s(5,13)],.route false,[0,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[[1,2,3,4,5,6,7,0,16,15,14,13,12,11,10,9,8],[8,9,10,11,12,13,14,1,2,3,4,5,6,7,0,16,15],[0,7,6,5,4,3,2,1,14,13,12,11,10,9,8,16,15],[0,7,6,5,4,3,2,1,14,15,16,8,9,10,11,12,13],[0,7,6,5,13,12,11,10,9,8,16,15,14,1,2,3,4],[4,3,2,1,0,7,6,5,13,12,11,10,9,8,16,15,14],[11,12,13,5,6,7,0,1,2,3,4,10,9,8,16,15,14],[5,6,7,0,1,2,3,4,10,9,8,16,15,14,13,12,11],[3,2,1,0,7,6,5,4,10,9,8,16,15,14,13,12,11]],[.pivot 10 false true,.pivot 10 false true,.pivot 15 false false,.pivot 8 true true,.pivot 13 true true,.pivot 13 false true,.pivot 11 false false,.pivot 14 true false,.pivot 7 false false]⟩
  sourceMarks := [(0,none),(1,some (0,false)),(2,none),(3,none),(4,some (1,false)),(5,none),(6,some (2,false)),(7,none),(8,some (3,false)),(9,none),(10,some (4,false)),(11,none)], targetMarks := [(0,none),(1,some (0,false)),(2,none),(8,some (3,false)),(9,none),(10,some (4,false)),(11,none),(6,some (2,false)),(7,none),(3,none),(4,some (1,false)),(5,none)]
  markedEdges := [s(1,10),s(4,9),s(0,1),s(2,3),s(3,4),s(5,6),s(7,8),s(9,10),s(0,11),s(2,8),s(6,11),s(3,7),s(0,5)], auxiliaryMarks := [(1,10),(4,9)]
  leftMarks := [1,4,6,8,10], rightMarks := [2,5,7,9,11]
  baseMarks := [0,1,3,4,5,7,8,10,11,13,14,16], baseSeparators := [2,6,9,12,15] }
private theorem growth3_inside_geometry : growth3_inside.checkGeometry = true := by rfl
private theorem growth3_inside_route : growth3_inside.payload.check growth3_inside.cost = true := by rfl
def squareModels : List MarkedRouteModel := [shortBlock,central1_02,central1_20,central1_22,central2_02,central2_20,central2_22,central3_02,central3_20,central3_22,favorable0,favorable1,favorable2,favorable3,favorable4,favorable5,favorable6,favorable7,favorable8,favorable9,favorable10,favorable11,favorable12,favorable13,favorable14,favorable15,favorable16,favorable17,favorable18,favorable19,favorable20,favorable21,favorable22,favorable23,favorable24,favorable25,favorable26,favorable27,favorable28,favorable29,favorable30,favorable31,favorable32,favorable33,favorable34,favorable35,favorable36,favorable37,favorable38,favorable39,favorable40,favorable41,favorable42,favorable43,favorable44,favorable45,favorable46,favorable47,favorable48,favorable49,favorable50,favorable51,favorable52,favorable53,favorable54,favorable55,growth0_last,growth0_inside,growth1_last,growth1_inside,growth2_inside,growth3_inside]
theorem squareModels_geometry : squareModels.all (fun m => m.checkGeometry) = true := by
  apply List.all_eq_true.mpr
  intro m hm
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hm
  have hi' : i < 72 := hi
  interval_cases i
  · exact shortBlock_geometry
  · exact central1_02_geometry
  · exact central1_20_geometry
  · exact central1_22_geometry
  · exact central2_02_geometry
  · exact central2_20_geometry
  · exact central2_22_geometry
  · exact central3_02_geometry
  · exact central3_20_geometry
  · exact central3_22_geometry
  · exact favorable0_geometry
  · exact favorable1_geometry
  · exact favorable2_geometry
  · exact favorable3_geometry
  · exact favorable4_geometry
  · exact favorable5_geometry
  · exact favorable6_geometry
  · exact favorable7_geometry
  · exact favorable8_geometry
  · exact favorable9_geometry
  · exact favorable10_geometry
  · exact favorable11_geometry
  · exact favorable12_geometry
  · exact favorable13_geometry
  · exact favorable14_geometry
  · exact favorable15_geometry
  · exact favorable16_geometry
  · exact favorable17_geometry
  · exact favorable18_geometry
  · exact favorable19_geometry
  · exact favorable20_geometry
  · exact favorable21_geometry
  · exact favorable22_geometry
  · exact favorable23_geometry
  · exact favorable24_geometry
  · exact favorable25_geometry
  · exact favorable26_geometry
  · exact favorable27_geometry
  · exact favorable28_geometry
  · exact favorable29_geometry
  · exact favorable30_geometry
  · exact favorable31_geometry
  · exact favorable32_geometry
  · exact favorable33_geometry
  · exact favorable34_geometry
  · exact favorable35_geometry
  · exact favorable36_geometry
  · exact favorable37_geometry
  · exact favorable38_geometry
  · exact favorable39_geometry
  · exact favorable40_geometry
  · exact favorable41_geometry
  · exact favorable42_geometry
  · exact favorable43_geometry
  · exact favorable44_geometry
  · exact favorable45_geometry
  · exact favorable46_geometry
  · exact favorable47_geometry
  · exact favorable48_geometry
  · exact favorable49_geometry
  · exact favorable50_geometry
  · exact favorable51_geometry
  · exact favorable52_geometry
  · exact favorable53_geometry
  · exact favorable54_geometry
  · exact favorable55_geometry
  · exact growth0_last_geometry
  · exact growth0_inside_geometry
  · exact growth1_last_geometry
  · exact growth1_inside_geometry
  · exact growth2_inside_geometry
  · exact growth3_inside_geometry
theorem squareModels_route : squareModels.all (fun m => m.payload.check m.cost) = true := by
  apply List.all_eq_true.mpr
  intro m hm
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hm
  have hi' : i < 72 := hi
  interval_cases i
  · exact shortBlock_route
  · exact central1_02_route
  · exact central1_20_route
  · exact central1_22_route
  · exact central2_02_route
  · exact central2_20_route
  · exact central2_22_route
  · exact central3_02_route
  · exact central3_20_route
  · exact central3_22_route
  · exact favorable0_route
  · exact favorable1_route
  · exact favorable2_route
  · exact favorable3_route
  · exact favorable4_route
  · exact favorable5_route
  · exact favorable6_route
  · exact favorable7_route
  · exact favorable8_route
  · exact favorable9_route
  · exact favorable10_route
  · exact favorable11_route
  · exact favorable12_route
  · exact favorable13_route
  · exact favorable14_route
  · exact favorable15_route
  · exact favorable16_route
  · exact favorable17_route
  · exact favorable18_route
  · exact favorable19_route
  · exact favorable20_route
  · exact favorable21_route
  · exact favorable22_route
  · exact favorable23_route
  · exact favorable24_route
  · exact favorable25_route
  · exact favorable26_route
  · exact favorable27_route
  · exact favorable28_route
  · exact favorable29_route
  · exact favorable30_route
  · exact favorable31_route
  · exact favorable32_route
  · exact favorable33_route
  · exact favorable34_route
  · exact favorable35_route
  · exact favorable36_route
  · exact favorable37_route
  · exact favorable38_route
  · exact favorable39_route
  · exact favorable40_route
  · exact favorable41_route
  · exact favorable42_route
  · exact favorable43_route
  · exact favorable44_route
  · exact favorable45_route
  · exact favorable46_route
  · exact favorable47_route
  · exact favorable48_route
  · exact favorable49_route
  · exact favorable50_route
  · exact favorable51_route
  · exact favorable52_route
  · exact favorable53_route
  · exact favorable54_route
  · exact favorable55_route
  · exact growth0_last_route
  · exact growth0_inside_route
  · exact growth1_last_route
  · exact growth1_inside_route
  · exact growth2_inside_route
  · exact growth3_inside_route
end Kazazi.FourSwitch
