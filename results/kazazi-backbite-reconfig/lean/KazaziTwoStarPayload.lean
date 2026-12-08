import KazaziGapExamples

namespace Kazazi

inductive TwoStarProofKind
  | bridge
  | route (reverse : Bool)
  deriving DecidableEq, Repr

/-- A pivot hint names an index and the two endpoint orientations. Each
hint is checked against the archived paths and the finite support. -/
inductive TwoStarTurn
  | same
  | pivot (atIndex : Nat) (reverseInput reverseOutput : Bool)
  deriving DecidableEq, Repr

/-- A positive model payload at its archived finite base. The graph is
exactly the union of the cycle edges and the advertised auxiliaries. -/
structure TwoStarPayload (n : Nat) where
  source : List (Fin n)
  target : List (Fin n)
  auxiliaries : List (Sym2 (Fin n))
  kind : TwoStarProofKind
  first : List (Fin n)
  tail : List (List (Fin n))
  turns : List TwoStarTurn

namespace TwoStarPayload

variable {n : Nat}

def edges (p : TwoStarPayload n) : List (Sym2 (Fin n)) :=
  cyclePairs p.source ++ cyclePairs p.target ++ p.auxiliaries

def last (p : TwoStarPayload n) : List (Fin n) :=
  (p.first :: p.tail).getLast (by simp)

private def checkPath (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : List (Fin n)) : Bool :=
  decide (p.Nodup ∧ (∀ v, v ∈ p) ∧ p.IsChain G.Adj)

private def checkClose (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : List (Fin n)) : Bool :=
  match p.getLast?, p.head? with
  | some x, some y => decide (G.Adj x y)
  | _, _ => false

private def checkCycle (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : List (Fin n)) : Bool :=
  checkPath G p && decide (3 ≤ p.length) && checkClose G p

private theorem checkPath_sound {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {p : List (Fin n)} (h : checkPath G p = true) : IsHamPath G p := by
  change p.Nodup ∧ (∀ v, v ∈ p) ∧ p.IsChain G.Adj
  exact of_decide_eq_true h

private theorem checkClose_sound {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {p : List (Fin n)} (h : checkClose G p = true) (h0 : 0 < p.length) :
    G.Adj p[p.length-1] p[0] := by
  unfold checkClose at h
  rw [List.head?_eq_getElem?,List.getLast?_eq_getElem?,List.getElem?_eq_getElem h0,
    List.getElem?_eq_getElem (by omega : p.length-1 < p.length)] at h
  exact of_decide_eq_true h

private theorem checkCycle_sound {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {p : List (Fin n)} (h : checkCycle G p = true) : IsHamCycle G p := by
  simp only [checkCycle,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨checkPath_sound h.1.1,h.1.2,by omega,checkClose_sound h.2 (by omega)⟩

private def checkPivot (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p q : List (Fin n)) (j : Nat) : Bool :=
  match p[0]?, p[j]? with
  | some x, some y => decide (2 ≤ j ∧ G.Adj x y ∧ q = backbiteAt p j)
  | _, _ => false

private theorem checkPivot_sound {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {p q : List (Fin n)} {j : Nat} (h : checkPivot G p q j = true) :
    LeftBackbiteStep G p q := by
  unfold checkPivot at h
  cases h0 : p[0]? with
  | none => simp [h0] at h
  | some x =>
    cases hj : p[j]? with
    | none => simp [h0,hj] at h
    | some y =>
      obtain ⟨hp0,hx⟩ := List.getElem?_eq_some_iff.mp h0
      obtain ⟨hpj,hy⟩ := List.getElem?_eq_some_iff.mp hj
      subst x
      subst y
      simp only [List.getElem?_eq_getElem hp0,List.getElem?_eq_getElem hpj,decide_eq_true_eq] at h
      exact ⟨j,hp0,hpj,h⟩

private def orient (p : List (Fin n)) (rev : Bool) : List (Fin n) :=
  if rev then p.reverse else p

private theorem same_oriented (p : List (Fin n)) (rev : Bool) : SameHamPath p (orient p rev) := by
  cases rev
  · exact Or.inl rfl
  · exact Or.inr rfl

private def checkStep (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p q : List (Fin n)) : TwoStarTurn → Bool
  | .same => decide (p = q)
  | .pivot j rp rq => checkPivot G (orient p rp) (orient q rq) j

private theorem checkStep_sound {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {p q : List (Fin n)} {turn : TwoStarTurn} (h : checkStep G p q turn = true) : BackbiteReach G p q := by
  cases turn with
  | same =>
    have he : p = q := of_decide_eq_true h
    subst q
    exact .refl
  | pivot j rp rq =>
    exact Relation.ReflTransGen.single ⟨_,_,same_oriented p rp,same_oriented q rq,checkPivot_sound h⟩

private def checkRoute (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (first : List (Fin n)) : List (List (Fin n)) → List TwoStarTurn → Bool
  | [],[] => true
  | p::tail,turn::turns => checkStep G first p turn && checkRoute G p tail turns
  | _,_ => false

private theorem checkRoute_sound {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (p : List (Fin n)) (tail : List (List (Fin n))) (turns : List TwoStarTurn)
    (h : checkRoute G p tail turns = true) :
    BackbiteReach G p ((p :: tail).getLast (by simp)) := by
  induction tail generalizing p turns with
  | nil => exact .refl
  | cons q tail ih =>
    cases turns with
    | nil => simp [checkRoute] at h
    | cons turn turns =>
      simp only [checkRoute,Bool.and_eq_true] at h
      exact (checkStep_sound h.1).trans (ih q turns h.2)

private theorem path_opening_of_pairs {G : SimpleGraph (Fin n)} {p c : List (Fin n)}
    (hp : IsHamPath G p) (hpos : 2 ≤ p.length)
    (he : (cyclePairs p).toFinset = (cyclePairs c).toFinset) :
    IsOpening G p c := by
  refine ⟨hp,by omega,?_⟩
  rw [← cycleEdgeFinset_eq_insert_pathEdgeFinset hpos,← cyclePairs_edges,← cyclePairs_edges,he]

/-- Pure kernel-reducible check of Hamiltonicity, both bridge costs and
all jumps, or of an opening, every pivot and the terminal descent. -/
def check (p : TwoStarPayload n) (k : Nat) : Bool :=
  let G := listedSupport p.edges
  checkCycle G p.source && checkCycle G p.target &&
  checkPath G p.first &&
  match p.kind with
  | .bridge =>
    p.tail.all (checkPath G) &&
    decide (4 ≤ k ∧ pairCost (pathPairs p.first) (cyclePairs p.source) ≤ k-3 ∧
      (p.first :: p.tail).IsChain (fun a b => pairCost (pathPairs a) (pathPairs b) ≤ k-4) ∧
      pairCost (pathPairs p.last) (cyclePairs p.target) ≤ k-3)
  | .route rev =>
    let start := if rev then p.target else p.source
    let dest := if rev then p.source else p.target
    (decide ((cyclePairs p.first).toFinset = (cyclePairs start).toFinset) &&
      checkRoute G p.first p.tail p.turns) &&
    (decide (3 ≤ k ∧ pairCost (pathPairs p.last) (cyclePairs dest) ≤ k-3) ||
      (checkCycle G p.last && decide (pairCost (cyclePairs p.last) (cyclePairs dest) < k)))

theorem sound (p : TwoStarPayload n) {k : Nat} (h : p.check k = true) :
    IsHamCycle (listedSupport p.edges) p.source ∧ IsHamCycle (listedSupport p.edges) p.target ∧
    LocalCertificate (listedSupport p.edges) p.source p.target k := by
  simp only [check,Bool.and_eq_true] at h
  have hH := checkCycle_sound h.1.1.1
  have hC := checkCycle_sound h.1.1.2
  have hFirst := checkPath_sound h.1.2
  refine ⟨hH,hC,?_⟩
  have hPos : 2 ≤ p.first.length := by
    rw [hFirst.length_eq,← hH.1.length_eq]
    have := hH.2.1
    omega
  cases he : p.kind with
  | bridge =>
    have hb := h.2
    simp only [he,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hb
    obtain ⟨hPaths,hk,hstart,hjump,hend⟩ := hb
    have hTail := fun P hP => checkPath_sound (hPaths P hP)
    refine .bridge p.first p.tail hFirst hTail hk ?_ ?_ ?_
    · simpa only [pairCost_eq,pathPairs_edges,cyclePairs_edges] using hstart
    · exact hjump.imp fun a b hab => by simpa only [pairCost_eq,pathPairs_edges] using hab
    · change edgeBeta (pathEdgeFinset p.last) (cycleEdgeFinset p.target) ≤ k - 3
      simpa only [pairCost_eq,pathPairs_edges,cyclePairs_edges] using hend
  | route rev =>
    have hRoute := h.2
    cases rev <;> simp [he] at hRoute
    · have hs := path_opening_of_pairs hFirst hPos hRoute.1.1
      have hr := checkRoute_sound p.first p.tail p.turns hRoute.1.2
      change BackbiteReach _ p.first p.last at hr
      rcases hRoute.2 with ⟨hk,ht⟩ | ⟨hcy,ht⟩
      · exact .routeCost hs hr hk (by simpa only [pairCost_eq,pathPairs_edges,cyclePairs_edges] using ht)
      · have hK := checkCycle_sound hcy
        exact .routeClosure hs hr hK hK.isOpening_self
          (by simpa only [pairCost_eq,cyclePairs_edges] using ht)
    · have hs := path_opening_of_pairs hFirst hPos hRoute.1.1
      have hr := checkRoute_sound p.first p.tail p.turns hRoute.1.2
      change BackbiteReach _ p.first p.last at hr
      rcases hRoute.2 with ⟨hk,ht⟩ | ⟨hcy,ht⟩
      · exact .reverseCost hs hr hk (by simpa only [pairCost_eq,pathPairs_edges,cyclePairs_edges] using ht)
      · have hK := checkCycle_sound hcy
        exact .reverseClosure hs hr hK hK.isOpening_self
          (by simpa only [pairCost_eq,cyclePairs_edges] using ht)

end TwoStarPayload
end Kazazi

#print axioms Kazazi.TwoStarProofKind
#print axioms Kazazi.TwoStarTurn
#print axioms Kazazi.TwoStarPayload
#print axioms Kazazi.TwoStarPayload.edges
#print axioms Kazazi.TwoStarPayload.last
#print axioms Kazazi.TwoStarPayload.check
#print axioms Kazazi.TwoStarPayload.sound
