import KazaziTwoStarPayload

namespace Kazazi

/-- A marked finite route and its two decorated Hamiltonian tours. Each
gap is independently extensible; the base contains one separator per gap. -/
structure MarkedRouteModel where
  marks : Nat
  gaps : Nat
  cost : Nat
  enough : 3 ≤ marks
  payload : TwoStarPayload (marks + gaps)
  sourceMarks : List (DecoratedMark (Fin marks) gaps)
  targetMarks : List (DecoratedMark (Fin marks) gaps)
  markedEdges : List (Sym2 (Fin marks))
  auxiliaryMarks : List (Fin marks × Fin marks)
  leftMarks : List (Fin marks)
  rightMarks : List (Fin marks)
  baseMarks : List (Fin (marks + gaps))
  baseSeparators : List (Fin (marks + gaps))

abbrev MarkedRouteModel.Mark (m : MarkedRouteModel) := Fin m.marks
abbrev MarkedRouteModel.Gap (m : MarkedRouteModel) := Fin m.gaps
abbrev MarkedRouteModel.Vertex (m : MarkedRouteModel) (q : m.Gap → Nat) := GapVertex m.Mark q
abbrev MarkedRouteModel.baseSize (m : MarkedRouteModel) := m.marks + m.gaps
def MarkedRouteModel.sourceTokens (m : MarkedRouteModel) := gapTourTokens m.sourceMarks
def MarkedRouteModel.targetTokens (m : MarkedRouteModel) := gapTourTokens m.targetMarks

namespace MarkedRouteModel

private def zero (m : MarkedRouteModel) : m.Mark := ⟨0,by have := m.enough; change 0 < _; omega⟩

private def left (m : MarkedRouteModel) (i : m.Gap) : m.Mark :=
  m.leftMarks[i.val]?.getD m.zero

private def right (m : MarkedRouteModel) (i : m.Gap) : m.Mark :=
  m.rightMarks[i.val]?.getD m.zero

def HasDistinctEnds (m : MarkedRouteModel) : Prop := ∀ i : m.Gap, m.left i ≠ m.right i

abbrev marked (m : MarkedRouteModel) (h : m.HasDistinctEnds) : MarkedGaps m.Mark m.gaps where
  markedEdges := listedSupport m.markedEdges
  left := m.left
  right := m.right
  distinct := h

private def baseLabel (m : MarkedRouteModel) : m.Vertex (fun _ => 1) → Fin m.baseSize
  | .inl a => m.baseMarks[a.val]?.getD ⟨0,by have := m.enough; change 0 < _; omega⟩
  | .inr ⟨i,_⟩ => m.baseSeparators[i.val]?.getD ⟨0,by have := m.enough; change 0 < _; omega⟩

private instance (m : MarkedRouteModel) (h : m.HasDistinctEnds) :
    DecidableRel (m.marked h).tourStep := by
  intro x y
  obtain ⟨a,b⟩ := x
  cases b with
  | none =>
    change Decidable ((listedSupport m.markedEdges).Adj a y.1)
    infer_instance
  | some t =>
    obtain ⟨i,r⟩ := t
    cases r
    · change Decidable (a = m.left i ∧ y.1 = m.right i)
      infer_instance
    · change Decidable (a = m.right i ∧ y.1 = m.left i)
      infer_instance

private def TourValid (m : MarkedRouteModel) (h : m.HasDistinctEnds)
    (tour : List (DecoratedMark m.Mark m.gaps)) : Prop :=
  let tokens := gapTourTokens tour
  let first : DecoratedMark m.Mark m.gaps := tour.headD (m.zero,none)
  tokens.head? = some (.inl m.zero) ∧ (tokens.map tokenIndex).Nodup ∧
    (∀ x, x ∈ tokens.map tokenIndex) ∧ (tour ++ [first]).IsChain (m.marked h).tourStep

private instance (m : MarkedRouteModel) (h : m.HasDistinctEnds)
    (tour : List (DecoratedMark m.Mark m.gaps)) : Decidable (m.TourValid h tour) := by
  unfold TourValid
  infer_instance

private theorem ham_of_tourValid {m : MarkedRouteModel} {h : m.HasDistinctEnds}
    {tour : List (DecoratedMark m.Mark m.gaps)} (ht : m.TourValid h tour) (q : m.Gap → Nat) :
    IsHamCycle ((m.marked h).support q) (expandGapOrder q (gapTourTokens tour)) := by
  obtain ⟨hHead,hnd,hcover,hchain⟩ := ht
  cases tour with
  | nil => simp [gapTourTokens] at hHead
  | cons first rest =>
    have hCard : 3 ≤ Fintype.card m.Mark := by
      exact (Fintype.card_fin _).symm ▸ m.enough
    exact (m.marked h).hamCycle_of_tour hCard first rest hnd hcover hchain q

private def closedSource (m : MarkedRouteModel) := m.sourceTokens ++ [.inl m.zero]
private def closedTarget (m : MarkedRouteModel) := m.targetTokens ++ [.inl m.zero]

private def tokenMarkEdge {A : Type*} {g : Nat} :
    GapToken A g → GapToken A g → List (Sym2 A)
  | .inl a,.inl b => [s(a,b)]
  | _,_ => []

private def tokenSeams {A : Type*} {g : Nat} : List (GapToken A g) → List (Sym2 A)
  | x :: y :: rest => tokenMarkEdge x y ++ tokenSeams (y::rest)
  | _ => []

private theorem tokenSeam_occurs {A : Type*} {g : Nat} {tokens : List (GapToken A g)}
    {x y : A} (h : s(x,y) ∈ tokenSeams tokens) :
    [.inl x,.inl y] <:+: tokens ∨ [.inl y,.inl x] <:+: tokens := by
  induction tokens with
  | nil => simp [tokenSeams] at h
  | cons a tail ih =>
    cases tail with
    | nil => simp [tokenSeams] at h
    | cons b tail =>
      simp only [tokenSeams,List.mem_append] at h
      rcases h with h | h
      · cases a <;> cases b <;> simp [tokenMarkEdge] at h
        rcases h with he | he
        · exact Or.inl ⟨[],tail,by simp [he.1,he.2]⟩
        · exact Or.inr ⟨[],tail,by simp [he.1,he.2]⟩
      · exact (ih h).imp (fun he => he.trans ((List.suffix_cons _ _).isInfix))
          (fun he => he.trans ((List.suffix_cons _ _).isInfix))

private def Geometry (m : MarkedRouteModel) (h : m.HasDistinctEnds) : Prop :=
  m.TourValid h m.sourceMarks ∧ m.TourValid h m.targetMarks ∧
  (expandGapOrder (fun _ => 1) m.sourceTokens).map m.baseLabel = m.payload.source ∧
  (expandGapOrder (fun _ => 1) m.targetTokens).map m.baseLabel = m.payload.target ∧
  m.payload.auxiliaries =
    m.auxiliaryMarks.map (fun (a,b) => s(m.baseLabel (.inl a),m.baseLabel (.inl b))) ∧
  m.auxiliaryMarks.all (fun (a,b) => decide ((listedSupport m.markedEdges).Adj a b)) = true ∧
  m.markedEdges.all (fun e => ((m.auxiliaryMarks.map fun p => s(p.1,p.2)) ++
    tokenSeams m.closedSource ++ tokenSeams m.closedTarget).contains e) = true ∧
  (∀ i, TokenOccurrence m.closedSource [.inl (m.left i),.inr (i,false),.inl (m.right i)])

private instance (m : MarkedRouteModel) :
    Decidable (∀ i : m.Gap, TokenOccurrence m.closedSource
      [.inl (m.left i),.inr (i,false),.inl (m.right i)]) := by
  unfold TokenOccurrence
  infer_instance

def checkGeometry (m : MarkedRouteModel) : Bool := by
  haveI : Decidable m.HasDistinctEnds := inferInstanceAs (Decidable (∀ i : m.Gap, m.left i ≠ m.right i))
  exact if h : m.HasDistinctEnds then
    decide (m.TourValid h m.sourceMarks) &&
    decide (m.TourValid h m.targetMarks) &&
    decide ((expandGapOrder (fun _ => 1) m.sourceTokens).map m.baseLabel = m.payload.source) &&
    decide ((expandGapOrder (fun _ => 1) m.targetTokens).map m.baseLabel = m.payload.target) &&
    decide (m.payload.auxiliaries =
      m.auxiliaryMarks.map (fun (a,b) => s(m.baseLabel (.inl a),m.baseLabel (.inl b)))) &&
    m.auxiliaryMarks.all (fun (a,b) => decide ((listedSupport m.markedEdges).Adj a b)) &&
    m.markedEdges.all (fun e => ((m.auxiliaryMarks.map fun p => s(p.1,p.2)) ++
      tokenSeams m.closedSource ++ tokenSeams m.closedTarget).contains e) &&
    decide (∀ i, TokenOccurrence m.closedSource [.inl (m.left i),.inr (i,false),.inl (m.right i)])
  else false

theorem geometry_of_check {m : MarkedRouteModel} (h : m.checkGeometry = true) :
    ∃ hd : m.HasDistinctEnds, m.Geometry hd := by
  unfold checkGeometry at h
  split at h
  · rename_i hd
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨hH,hC⟩,hmH⟩,hmC⟩,ha⟩,hh⟩,hs⟩,hr⟩
    exact ⟨hd,hH,hC,hmH,hmC,ha,hh,hs,hr⟩
  · contradiction

theorem expanded_model_cycle {m : MarkedRouteModel} {h : m.HasDistinctEnds}
    {q : m.Gap → Nat} {tour : List (DecoratedMark m.Mark m.gaps)} (ht : m.TourValid h tour) :
    IsHamCycle ((m.marked h).support q) (expandGapOrder q (gapTourTokens tour)) :=
  ham_of_tourValid ht q

theorem cert_over_marked_support {m : MarkedRouteModel} {h : m.HasDistinctEnds}
    (hm : m.Geometry h) (hc : m.payload.check m.cost = true) (q : m.Gap → Nat) :
    LocalCertificate ((m.marked h).support q)
      (expandGapOrder q m.sourceTokens) (expandGapOrder q m.targetTokens) m.cost := by
  obtain ⟨hSource,hTarget,hBaseSource,hBaseTarget,hAux,hAuxAdj,_,_⟩ := hm
  obtain ⟨hH,hC,hCert⟩ := m.payload.sound hc
  have hSourceBase := expanded_model_cycle (q := fun _ => 1) hSource
  have hBij : Function.Bijective m.baseLabel := by
    have hNodup : ((expandGapOrder (fun _ => 1) m.sourceTokens).map m.baseLabel).Nodup :=
      hBaseSource.symm ▸ hH.1.1
    refine ⟨fun x y hxy => (List.nodup_map_iff_inj_on hSourceBase.1.1).mp hNodup
      x (hSourceBase.1.2.1 x) y (hSourceBase.1.2.1 y) hxy,?_⟩
    intro v
    have hv : v ∈ (expandGapOrder (fun _ => 1) m.sourceTokens).map m.baseLabel :=
      hBaseSource.symm ▸ hH.1.2.1 v
    obtain ⟨x,_,hx⟩ := List.mem_map.mp hv
    exact ⟨x,hx⟩
  let base : m.Vertex (fun _ => 1) ≃ Fin m.baseSize := Equiv.ofBijective m.baseLabel hBij
  let graph := (m.marked h).support (fun _ => 1)
  have hReindex (O : List (m.Vertex (fun _ => 1))) (L : List (Fin m.baseSize))
      (he : O.map m.baseLabel = L) : L.map base.symm = O := by
    change O.map base = L at he
    rw [← he,List.map_map]
    have he' : (⇑base.symm ∘ ⇑base) = id := funext base.symm_apply_apply
    rw [he',List.map_id]
  have eh := hReindex _ _ hBaseSource
  have ec := hReindex _ _ hBaseTarget
  have hs : IsHamCycle graph (m.payload.source.map base.symm) :=
    eh.symm ▸ expanded_model_cycle hSource
  have ht : IsHamCycle graph (m.payload.target.map base.symm) :=
    ec.symm ▸ expanded_model_cycle hTarget
  have hSub {x y : Fin m.baseSize} (he : (listedSupport m.payload.edges).Adj x y) :
      graph.Adj (base.symm x) (base.symm y) := by
    have hmem := he.2
    simp only [TwoStarPayload.edges,List.mem_append] at hmem
    rcases hmem with (hmem | hmem) | hmem
    · exact adj_of_mapped_cyclePair base.symm hs hmem
    · exact adj_of_mapped_cyclePair base.symm ht hmem
    · rw [hAux,List.mem_map] at hmem
      obtain ⟨⟨a,b⟩,hm,he⟩ := hmem
      have hab : (listedSupport m.markedEdges).Adj a b :=
        of_decide_eq_true (List.all_eq_true.mp hAuxAdj (a,b) hm)
      change s(base (.inl a),base (.inl b)) = s(x,y) at he
      rcases Sym2.eq_iff.mp he with he | he
      · rw [← he.1,← he.2,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
        exact Or.inl hab
      · rw [← he.2,← he.1,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
        exact Or.inl ((listedSupport m.markedEdges).adj_symm hab)
  apply (m.marked h).transport _ _ m.cost
    (fun _ => expanded_model_cycle hSource) (fun _ => expanded_model_cycle hTarget) _ q
  change LocalCertificate graph (expandGapOrder (fun _ => 1) m.sourceTokens)
    (expandGapOrder (fun _ => 1) m.targetTokens) m.cost
  have hz := hCert.map_of_adj base.symm (fun {_ _} hv => hSub hv) hH hC
  rwa [eh,ec] at hz

private theorem ambient_closed_order {m : MarkedRouteModel} {V : Type*} [Fintype V]
    {q : m.Gap → Nat} (e : m.Vertex q → V) {G : SimpleGraph V}
    {tokens : List (GapToken m.Mark m.gaps)} (hHead : tokens.head? = some (.inl m.zero))
    (hc : IsHamCycle G ((expandGapOrder q tokens).map e)) :
    (expandGapOrder q (tokens ++ [.inl m.zero])).IsChain (fun x y => G.Adj (e x) (e y)) := by
  cases tokens with
  | nil => simp at hHead
  | cons a tail =>
    cases (Option.some.inj hHead)
    exact expanded_closed_chain q e m.zero tail hc

theorem cert_in_ambient {m : MarkedRouteModel} {h : m.HasDistinctEnds}
    (hm : m.Geometry h) (hp : m.payload.check m.cost = true) {V : Type*} [Fintype V]
    (q : m.Gap → Nat) (e : m.Vertex q ≃ V) {G : SimpleGraph V}
    (hH : IsHamCycle G ((expandGapOrder q m.sourceTokens).map e))
    (hC : IsHamCycle G ((expandGapOrder q m.targetTokens).map e))
    (ha : ∀ a b, (a,b) ∈ m.auxiliaryMarks → G.Adj (e (.inl a)) (e (.inl b))) :
    LocalCertificate G ((expandGapOrder q m.sourceTokens).map e)
      ((expandGapOrder q m.targetTokens).map e) m.cost := by
  have hCert := cert_over_marked_support hm hp q
  obtain ⟨hSource,hTarget,_,_,_,_,hSeams,hRails⟩ := hm
  let R := fun x y => G.Adj (e x) (e y)
  have hSrc : (expandGapOrder q m.closedSource).IsChain R := ambient_closed_order e hSource.1 hH
  have hTgt : (expandGapOrder q m.closedTarget).IsChain R := ambient_closed_order e hTarget.1 hC
  have hSeam {tokens : List (GapToken m.Mark m.gaps)} {a b : m.Mark}
      (hc : (expandGapOrder q tokens).IsChain R)
      (ho : [.inl a,.inl b] <:+: tokens) : R (.inl a) (.inl b) :=
    (hc.infix (ho.flatMap _)).rel
  have hSub {x y : m.Vertex q} (he : ((m.marked h).support q).Adj x y) : R x y := by
    rcases he with hm | ⟨i,j,hp | hp⟩
    · cases x with
      | inl a =>
        cases y with
        | inl b =>
          have hd : (listedSupport m.markedEdges).Adj a b := hm
          have hc := List.contains_iff_mem.mp (List.all_eq_true.mp hSeams _ hd.2)
          simp only [List.mem_append] at hc
          rcases hc with (haux | ho) | ho
          · obtain ⟨⟨x,y⟩,hm,he⟩ := List.mem_map.mp haux
            change s(x,y) = s(a,b) at he
            change G.Adj (e (.inl a)) (e (.inl b))
            rcases Sym2.eq_iff.mp he with he | he
            · rw [← he.1,← he.2]
              exact ha x y hm
            · rw [← he.2,← he.1]
              exact G.adj_symm (ha x y hm)
          · exact (tokenSeam_occurs ho).elim (hSeam hSrc) (fun hh => G.adj_symm (hSeam hSrc hh))
          · exact (tokenSeam_occurs ho).elim (hSeam hTgt) (fun hh => G.adj_symm (hSeam hTgt hh))
        | inr b => exact hm.elim
      | inr b => cases y <;> exact hm.elim
    · exact (m.marked h).interval_of_chain q i (hSrc.infix ((hRails i).infix.flatMap _)) hp.1 hp.2
    · exact G.adj_symm ((m.marked h).interval_of_chain q i
        (hSrc.infix ((hRails i).infix.flatMap _)) hp.1 hp.2)
  exact hCert.map_of_adj e (fun {_ _} hh => hSub hh)
    (expanded_model_cycle hSource) (expanded_model_cycle hTarget)

end MarkedRouteModel

theorem MarkedRouteModel.transport_checked (m : MarkedRouteModel)
    (hc : m.checkGeometry = true) (hp : m.payload.check m.cost = true)
    {V : Type*} [Fintype V] (q : m.Gap → Nat) (e : m.Vertex q ≃ V) {G : SimpleGraph V}
    (hH : IsHamCycle G ((expandGapOrder q m.sourceTokens).map e))
    (hC : IsHamCycle G ((expandGapOrder q m.targetTokens).map e))
    (ha : ∀ a b, (a,b) ∈ m.auxiliaryMarks → G.Adj (e (.inl a)) (e (.inl b))) :
    LocalCertificate G ((expandGapOrder q m.sourceTokens).map e)
      ((expandGapOrder q m.targetTokens).map e) m.cost := by
  obtain ⟨_,h⟩ := MarkedRouteModel.geometry_of_check hc
  exact MarkedRouteModel.cert_in_ambient h hp q e hH hC ha

/-- The Hamiltonian source order supplies the relabeling equivalence. The
caller gives the actual lists between marks, with no length restrictions. -/
theorem MarkedRouteModel.transport_layout (m : MarkedRouteModel)
    (hc : m.checkGeometry = true) (hp : m.payload.check m.cost = true)
    {V : Type*} [Fintype V] {G : SimpleGraph V} (mark : m.Mark → V) (gap : m.Gap → List V)
    (hH : IsHamCycle G (m.sourceTokens.flatMap (readGapToken mark gap)))
    (hC : IsHamCycle G (m.targetTokens.flatMap (readGapToken mark gap)))
    (ha : ∀ a b, (a,b) ∈ m.auxiliaryMarks → G.Adj (mark a) (mark b)) :
    LocalCertificate G (m.sourceTokens.flatMap (readGapToken mark gap))
      (m.targetTokens.flatMap (readGapToken mark gap)) m.cost := by
  let q := fun i => (gap i).length
  let f := labelGapLayout mark gap
  obtain ⟨hd,hg⟩ := MarkedRouteModel.geometry_of_check hc
  have hSrc := MarkedRouteModel.expanded_model_cycle (m := m) (h := hd) (q := q) hg.1
  have h1 : IsHamCycle G ((expandGapOrder q m.sourceTokens).map f) :=
    (expandGapOrder_map_layout mark gap _).symm ▸ hH
  have h2 : IsHamCycle G ((expandGapOrder q m.targetTokens).map f) :=
    (expandGapOrder_map_layout mark gap _).symm ▸ hC
  have bij : Function.Bijective f := by
    refine ⟨fun x y he => (List.nodup_map_iff_inj_on hSrc.1.1).mp h1.1.1
      x (hSrc.1.2.1 x) y (hSrc.1.2.1 y) he,?_⟩
    intro y
    obtain ⟨x,_,hx⟩ := List.mem_map.mp (h1.1.2.1 y)
    exact ⟨x,hx⟩
  let e := Equiv.ofBijective f bij
  have result := m.transport_checked hc hp q e h1 h2 ha
  change LocalCertificate G ((expandGapOrder q m.sourceTokens).map f)
    ((expandGapOrder q m.targetTokens).map f) _ at result
  simpa only [q,f,expandGapOrder_map_layout] using result

end Kazazi

#print axioms Kazazi.MarkedRouteModel.transport_checked
#print axioms Kazazi.MarkedRouteModel.transport_layout
