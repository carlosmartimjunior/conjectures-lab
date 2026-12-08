import KazaziFilters
import KazaziTwoStarPayload
import Mathlib.Data.List.Permutation

namespace Kazazi.FourSwitch

/-- Slot 2*i names the start and 2*i+1 the end. The singleton mask identifies them. -/
def slot (mask token : Nat) : Nat :=
  if mask.testBit (token / 2) then 2*(token/2) else token

def block (mask token : Nat) : List Nat :=
  let a := slot mask token
  let b := slot mask (token ^^^ 1)
  if a = b then [a] else [a,b]

def source : List Nat := [0,2,4,6]

def permutations : List (List Nat) := [[1,2,3],[1,3,2],[2,1,3],[2,3,1],[3,1,2],[3,2,1]]

theorem permutations_complete :
    permutations.toFinset = ([1,2,3] : List Nat).permutations'.toFinset := by decide

def word (order signs : Nat) : List Nat :=
  0 :: (permutations[order]!).zipIdx.map fun (i,j) => 2*i + (signs.testBit j).toNat

def pair (a b : Nat) := (min a b, max a b)

def seams (mask : Nat) (w : List Nat) : List (Nat × Nat) :=
  (w.zip (w.rotate 1)).map fun (a,b) => pair (slot mask (a ^^^ 1)) (slot mask b)

def physicalKey (mask : Nat) (w : List Nat) :=
  (mask, (seams mask w).toFinset)

def baseBeta (mask : Nat) (w : List Nat) : Nat :=
  pairCost (cyclePairs (source.flatMap (block mask))) (cyclePairs (w.flatMap (block mask)))

inductive Method | smaller | direct | intermediate | squares
  deriving DecidableEq, Repr, Inhabited

structure Row where
  id : Nat
  mask : Nat
  target : List Nat
  method : Method
  deriving Inhabited

def Row.key (r : Row) := physicalKey r.mask r.target

structure Hint where
  first : Nat × Nat
  second : Nat × Nat
  plan : OrdinalPlan

def decodeSlot (v : Nat) : OrdinalSlot := (v / 2, v % 2 == 1)
def decode (e : Nat × Nat) : OrdinalEdge := (decodeSlot e.1,decodeSlot e.2)

def Hint.check (w : Hint) (r : Row) : Bool :=
  decide (w.first ∈ seams r.mask r.target ∧ w.second ∈ seams r.mask r.target ∧
    w.plan.opening < 4) && checkOrdinalPlan 4 r.mask (decode w.first) (decode w.second) w.plan

/-- Checking the two named seams suffices to execute the archived plan on arbitrary
positive lengths with this singleton mask. The red opening is derived from the decomposition. -/
theorem Hint.transport {V : Type*} [Fintype V] {G : SimpleGraph V} {H C : List V}
    (d : BlockDecomp G H C 4) (hH : IsHamCycle G H) (hC : IsHamCycle G C) (z : V)
    {r : Row} {w : Hint} (hc : w.check r = true)
    (hm : ∀ i : Fin 4, r.mask.testBit i = decide ((d.blockAt i).length = 1))
    (hs : ∀ e ∈ seams r.mask r.target,
      s(d.ordinalVertex z (decode e).1,d.ordinalVertex z (decode e).2) ∈ cycleEdgeFinset C) :
    LocalCertificate G H C 4 := by
  simp only [Hint.check,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact localCertificate_of_checkedOrdinalPlan d hH hC z hm w.plan hc.1.2.2 hc.2
    (hs _ hc.1.1) (hs _ hc.1.2.1)

end Kazazi.FourSwitch

#check Kazazi.FourSwitch.Hint.transport
#print axioms Kazazi.FourSwitch.permutations_complete
#print axioms Kazazi.FourSwitch.Hint.transport
