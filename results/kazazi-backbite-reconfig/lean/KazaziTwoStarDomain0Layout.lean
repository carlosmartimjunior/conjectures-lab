import KazaziTwoStarDomain0Data
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

namespace Kazazi

open Classical

private structure DomainZeroBlocks (V : Type*) where
  left : Fin 7 → V
  right : Fin 7 → V
  gap : Fin 7 → List V

private def DomainZeroBlocks.block {V : Type*} (b : DomainZeroBlocks V) (i : Fin 7) : List V :=
  b.left i :: (b.gap i ++ [b.right i])

private theorem exists_two_anchor_split {V : Type*} (p : List V) (hn : 2 ≤ p.length) :
    ∃ (a : V) (gap : List V) (b : V), p = a :: (gap ++ [b]) := by
  cases p with
  | nil => simp at hn
  | cons a p =>
    have hp : p ≠ [] := by rintro rfl; simp at hn
    exact ⟨a,p.dropLast,p.getLast hp,by rw [List.dropLast_append_getLast]⟩

private theorem domainZero_normalize_blocks {V : Type*} [Fintype V]
    {G : SimpleGraph V} {H C : List V} {k : Nat} (d : BlockDecomp G H C k)
    (hf : domainZeroCert.fitsLengths (d.blocks.map List.length) = true) :
    ∃ b : DomainZeroBlocks V, d.blocks = List.ofFn b.block := by
  classical
  have hk : d.blocks.length = 7 := by
    have hh := hf
    simp only [TwoStarDomainCert.fitsLengths,Bool.and_eq_true,beq_iff_eq,List.length_map] at hh
    exact hh.1
  let block (i : Fin 7) := d.blocks[i.val]'(hk.symm ▸ i.isLt)
  have hn (i : Fin 7) : 2 ≤ (block i).length := by
    apply (domainZeroCert.fitsLengths_at hf
      (show domainZeroCert.lengthFloor[i.val]? = some 2 from ?_)
      (show (d.blocks.map List.length)[i.val]? = some (block i).length from ?_)).1
    · revert i
      decide
    · have hi : i.val < d.blocks.length := by rw [hk]; exact i.isLt
      simp [List.getElem?_eq_getElem hi,block]
  choose a gap z he using fun i => exists_two_anchor_split (block i) (hn i)
  refine ⟨⟨a,z,gap⟩,?_⟩
  apply List.ext_getElem
  · simpa using hk
  · intro i hi hj
    simpa only [List.getElem_ofFn,DomainZeroBlocks.block] using he ⟨i,by simpa using hj⟩

private theorem twoStarAnchorPart_two {V : Type*} (a z : V) (g : List V) :
    twoStarAnchorPart 2 (a :: (g ++ [z])) = [a,z] := by
  have h : (a :: (g ++ [z])).length - 2 = g.length := by simp
  unfold twoStarAnchorPart
  rw [h]
  change [a] ++ (a :: (g ++ [z])).drop (1 + g.length) = [a,z]
  rw [Nat.add_comm 1 g.length]
  change a :: (g ++ [z]).drop g.length = [a,z]
  rw [List.drop_left]

private theorem twoStarGapPart_two {V : Type*} (a z : V) (g : List V) :
    twoStarGapPart 2 (a :: (g ++ [z])) = g := by
  have h : (a :: (g ++ [z])).length - 2 = g.length := by simp
  unfold twoStarGapPart
  rw [h]
  change (g ++ [z]).take g.length = g
  exact List.take_left

private def DomainZeroBlocks.anchors {V : Type*} (b : DomainZeroBlocks V) : List V :=
  (List.finRange 7).flatMap fun i => [b.left i,b.right i]

private theorem domainZero_partition_anchors {V : Type*} (b : DomainZeroBlocks V) :
    (twoStarPartition domainZeroCert.lengthFloor (List.ofFn b.block)).1 = b.anchors := by
  unfold twoStarPartition DomainZeroBlocks.anchors
  have he : domainZeroCert.lengthFloor = List.replicate 7 2 := by decide
  rw [he,List.ofFn_eq_map]
  simp [List.finRange_succ,List.replicate_succ,DomainZeroBlocks.block,twoStarAnchorPart_two]

private theorem domainZero_partition_gaps {V : Type*} (b : DomainZeroBlocks V) :
    twoStarDomainGaps domainZeroCert (List.ofFn b.block) = List.ofFn b.gap := by
  unfold twoStarDomainGaps twoStarPartition
  have hf : domainZeroCert.freeBlocks = [0,1,2,3,4,5,6] := by decide
  have he : domainZeroCert.lengthFloor = List.replicate 7 2 := by decide
  rw [hf,he,List.ofFn_eq_map,List.ofFn_eq_map]
  simp [List.finRange_succ,List.replicate_succ,DomainZeroBlocks.block,twoStarGapPart_two]

private inductive DomainZeroPiece
  | left (i : Fin 7)
  | right (i : Fin 7)
  | gap (i : Fin 7)
  | before | after | first | second
  deriving DecidableEq

private structure DomainZeroCut (V : Type*) where
  before : List V
  first : V
  second : V
  after : List V

private def DomainZeroCut.Fits {V : Type*} (r : DomainZeroCut V) (b : DomainZeroBlocks V) :
    DomainZeroSplit → Prop
  | .plain => True
  | .first i => b.gap i = r.first :: r.after
  | .last i => b.gap i = r.before ++ [r.first]
  | .interior i => b.gap i = r.before ++ r.first :: r.after
  | .consecutive i => b.gap i = r.before ++ r.first :: r.second :: r.after

private def DomainZeroCut.read {V : Type*} (r : DomainZeroCut V) (b : DomainZeroBlocks V) :
    DomainZeroPiece → List V
  | .left i => [b.left i]
  | .right i => [b.right i]
  | .gap i => b.gap i
  | .before => r.before
  | .after => r.after
  | .first => [r.first]
  | .second => [r.second]

private def DomainZeroSplit.blockPieces (s : DomainZeroSplit) (i : Fin 7) : List DomainZeroPiece :=
  [.left i] ++ (match s with
    | .plain => [.gap i]
    | .first j => if i = j then [.first,.after] else [.gap i]
    | .last j => if i = j then [.before,.first] else [.gap i]
    | .interior j => if i = j then [.before,.first,.after] else [.gap i]
    | .consecutive j => if i = j then [.before,.first,.second,.after] else [.gap i]) ++ [.right i]

private theorem DomainZeroCut.read_blockPieces {V : Type*} (r : DomainZeroCut V) (b : DomainZeroBlocks V)
    {s : DomainZeroSplit} (h : r.Fits b s) (i : Fin 7) :
    (s.blockPieces i).flatMap (r.read b) = b.block i := by
  cases s
  all_goals
    first
    | rfl
    | rename_i j
      by_cases he : i = j
      · subst i
        simp [DomainZeroCut.Fits] at h
        simp [DomainZeroSplit.blockPieces,DomainZeroCut.read,DomainZeroBlocks.block,h,List.append_assoc]
      · simp [DomainZeroSplit.blockPieces,DomainZeroCut.read,DomainZeroBlocks.block,he]

private def domainZeroMarkPiece (a : Nat) : DomainZeroPiece :=
  if a < 14 then if a % 2 = 0 then .left (Fin.ofNat _ (a/2)) else .right (Fin.ofNat _ (a/2))
  else if a = 14 then .first else .second

private def domainZeroExtraGap (j : Fin 7) (i : Nat) : DomainZeroPiece :=
  if i = j.val then .before
  else if i = j.val+1 then .after
  else if i ≤ j.val then .gap (Fin.ofNat _ i) else .gap (Fin.ofNat _ (i-1))

private def domainZeroGapPiece (s : DomainZeroSplit) (i : Nat) : DomainZeroPiece :=
  match s with
  | .plain => .gap (Fin.ofNat _ i)
  | .first j => if i = j.val then .after else .gap (Fin.ofNat _ i)
  | .last j => if i = j.val then .before else .gap (Fin.ofNat _ i)
  | .interior j | .consecutive j => domainZeroExtraGap j i

private def DomainZeroCut.mark {V : Type*} (r : DomainZeroCut V) (b : DomainZeroBlocks V)
    (a : Nat) : V :=
  if a < 14 then if a % 2 = 0 then b.left (Fin.ofNat _ (a/2)) else b.right (Fin.ofNat _ (a/2))
  else if a = 14 then r.first else r.second

private theorem DomainZeroCut.read_mark {V : Type*} (r : DomainZeroCut V) (b : DomainZeroBlocks V)
    (a : Nat) : r.read b (domainZeroMarkPiece a) = [r.mark b a] := by
  unfold domainZeroMarkPiece DomainZeroCut.mark
  split <;> split <;> rfl

private def DomainZeroModel.piece (m : DomainZeroModel) :
    GapToken m.Mark m.split.gaps → DomainZeroPiece
  | .inl a => domainZeroMarkPiece a.val
  | .inr (i,_) => domainZeroGapPiece m.split i.val

private def DomainZeroModel.forward (m : DomainZeroModel) :
    GapToken m.Mark m.split.gaps → Prop
  | .inl _ => True
  | .inr (_,rev) => rev = false

private instance (m : DomainZeroModel) (t : GapToken m.Mark m.split.gaps) : Decidable (m.forward t) := by
  cases t with
  | inl a => exact isTrue trivial
  | inr t => exact inferInstanceAs (Decidable (t.2 = false))

private def domainZeroSignedOrder {A : Type*} (reverse : A → A) (atBlock : Nat → A) : List A :=
  [atBlock 0,reverse (atBlock 4),reverse (atBlock 5),reverse (atBlock 6),
    atBlock 3,atBlock 2,atBlock 1]

/-- The blue cycle's block word, with the same convention on orientation
as the archived domain. -/
def domainZeroTargetOrder {V : Type*} (blocks : List (List V)) : List V :=
  (domainZeroSignedOrder List.reverse (fun i => blocks[i]?.getD [])).flatten

/-- Compatibility specifies the seven independent lower bounds and the
blue word, up to the presentation of the unoriented cycle. -/
def DomainZeroCompatible {V : Type*} [Fintype V] {G : SimpleGraph V} {H C : List V}
    {k : Nat} (d : BlockDecomp G H C k) : Prop :=
  domainZeroCert.fitsLengths (d.blocks.map List.length) = true ∧
  ∃ rot, C.rotate rot = domainZeroTargetOrder d.blocks ∨
    C.reverse.rotate rot = domainZeroTargetOrder d.blocks

private def DomainZeroModel.PiecesValid (m : DomainZeroModel) : Prop :=
  m.blockTokens.flatten = m.sourceTokens ∧
  (domainZeroSignedOrder reverseGapTokens (fun i => m.blockTokens[i]?.getD [])).flatten =
    m.targetTokens ∧
  m.blockTokens.map (List.map m.piece) = List.ofFn m.split.blockPieces ∧
  m.blockTokens.flatten.all (fun t => decide (m.forward t)) = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem domainZero_pieces_checked :
    domainZeroModels.all (fun m => decide (m.blockTokens.flatten = m.sourceTokens ∧
      (domainZeroSignedOrder reverseGapTokens (fun i => m.blockTokens[i]?.getD [])).flatten =
        m.targetTokens ∧
      m.blockTokens.map (List.map m.piece) = List.ofFn m.split.blockPieces ∧
      m.blockTokens.flatten.all (fun t => decide (m.forward t)) = true)) = true := by
  decide +kernel

private theorem DomainZeroModel.pieces_of_mem {m : DomainZeroModel} (hm : m ∈ domainZeroModels) :
    m.PiecesValid := by
  unfold DomainZeroModel.PiecesValid
  exact of_decide_eq_true (List.all_eq_true.mp domainZero_pieces_checked m hm)

private theorem DomainZeroModel.read_physical_orders {m : DomainZeroModel} (hm : m ∈ domainZeroModels)
    {V : Type*} {b : DomainZeroBlocks V} {r : DomainZeroCut V} (hFit : r.Fits b m.split) :
    let mark := fun a : m.Mark => r.mark b a.val
    let gaps := fun i : m.Gap => r.read b (domainZeroGapPiece m.split i.val)
    m.sourceTokens.flatMap (readGapToken mark gaps) = (List.ofFn b.block).flatten ∧
    m.targetTokens.flatMap (readGapToken mark gaps) = domainZeroTargetOrder (List.ofFn b.block) := by
  dsimp only
  let read := readGapToken (fun a : m.Mark => r.mark b a.val)
    (fun i : m.Gap => r.read b (domainZeroGapPiece m.split i.val))
  obtain ⟨hSrc,hTgt,hPieces,hForward⟩ := m.pieces_of_mem hm
  have hRead (t : GapToken m.Mark m.split.gaps) (ht : t ∈ m.blockTokens.flatten) :
      read t = r.read b (m.piece t) := by
    have hf : m.forward t := of_decide_eq_true (List.all_eq_true.mp hForward t ht)
    cases t with
    | inl a => exact (r.read_mark b a.val).symm
    | inr t =>
      obtain ⟨i,rev⟩ := t
      change rev = false at hf
      subst rev
      rfl
  have hBlocks : m.blockTokens.map (fun tokens => tokens.flatMap read) = List.ofFn b.block := by
    calc
      _ = m.blockTokens.map (fun tokens => (tokens.map m.piece).flatMap (r.read b)) := by
        apply List.map_congr_left
        intro tokens ht
        rw [List.flatMap_map]
        apply List.flatMap_congr
        intro t hm
        exact hRead t (List.mem_flatten.mpr ⟨tokens,ht,hm⟩)
      _ = (List.ofFn m.split.blockPieces).map (fun pieces => pieces.flatMap (r.read b)) := by
        rw [← hPieces,List.map_map]
        rfl
      _ = _ := by
        rw [List.map_ofFn]
        congr 1
        funext i
        exact r.read_blockPieces b hFit i
  have hBlock (i : Nat) :
      (m.blockTokens[i]?.getD []).flatMap read = (List.ofFn b.block)[i]?.getD [] := by
    have h := congrArg (fun blocks : List (List V) => blocks[i]?) hBlocks
    rw [List.getElem?_map] at h
    have heq := congrArg (fun l : Option (List V) => l.getD []) h
    cases he : m.blockTokens[i]? <;> simpa [he] using heq
  have hFlatten (L : List (List (GapToken m.Mark m.split.gaps))) :
      L.flatten.flatMap read = (L.map (fun tokens => tokens.flatMap read)).flatten := by
    induction L with
    | nil => rfl
    | cons tokens rest ih => simp [List.flatMap_append,ih]
  constructor
  · rw [← hSrc,hFlatten,hBlocks]
  · rw [← hTgt,domainZeroTargetOrder]
    rw [hFlatten]
    have hRev (xs : List (GapToken m.Mark m.split.gaps)) :
        (reverseGapTokens xs).flatMap read = (xs.flatMap read).reverse :=
      read_reverseGapTokens _ _ xs
    simp [domainZeroSignedOrder,hRev,hBlock]

private def domainZeroWeakBlock (i : Nat) : Fin 7 :=
  ([0,1,2,3,6] : List (Fin 7))[i]?.getD 0

private def domainZeroArmSplit : TwoStarMark → Option DomainZeroSplit
  | .anchor _ => none
  | .first i => some (.first (domainZeroWeakBlock i))
  | .last i => some (.last (domainZeroWeakBlock i))
  | .interior i => some (.interior (Fin.ofNat _ i))
  | .consecutive i _ => some (.consecutive (Fin.ofNat _ i))

private def domainZeroArmValid (shape : DomainZeroSplit) : TwoStarMark → Prop
  | .anchor i => i < 14
  | .first i => i < 5 ∧ shape = .first (domainZeroWeakBlock i)
  | .last i => i < 5 ∧ shape = .last (domainZeroWeakBlock i)
  | .interior i => i < 7 ∧ shape = .interior (Fin.ofNat _ i)
  | .consecutive i _ => i < 7 ∧ shape = .consecutive (Fin.ofNat _ i)

private instance (s : DomainZeroSplit) (m : TwoStarMark) : Decidable (domainZeroArmValid s m) := by
  cases m <;> unfold domainZeroArmValid <;> infer_instance

private def domainZeroArmId : TwoStarMark → Nat
  | .anchor i => i
  | .consecutive _ true => 15
  | _ => 14

private def domainZeroArmEdge (a : TwoStarArm) : Sym2 Nat :=
  s((if a.1 then 5 else 8),domainZeroArmId a.2)

private def DomainZeroModel.KeyValid (m : DomainZeroModel) (key : List TwoStarArm) : Prop :=
  (m.split = .plain ∨ m.split ∈ key.filterMap (fun a => domainZeroArmSplit a.2)) ∧
  key.all (fun a => decide (domainZeroArmValid m.split a.2)) = true ∧
  m.auxiliaryMarks.all (fun (a,b) => (key.map domainZeroArmEdge).contains s(a.val,b.val)) = true

private instance (m : DomainZeroModel) (key : List TwoStarArm) : Decidable (m.KeyValid key) := by
  unfold DomainZeroModel.KeyValid
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem domainZero_key_layout_checked :
    domainZeroModels.all (fun m => m.keys.all fun key => decide (m.KeyValid key)) = true := by
  decide +kernel

private theorem DomainZeroModel.keyValid_of_mem {m : DomainZeroModel} (hm : m ∈ domainZeroModels)
    {key : List TwoStarArm} (hk : key ∈ m.keys) : m.KeyValid key :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp domainZero_key_layout_checked m hm) key hk)

private theorem domainZero_weak_gaps {V : Type*} (b : DomainZeroBlocks V) :
    twoStarWeakPairs domainZeroCert.growth (List.ofFn b.gap) =
      [(true,b.gap 0),(true,b.gap 1),(false,b.gap 2),(false,b.gap 3),(true,b.gap 6)] := by
  have hg : domainZeroCert.growth = [.forward,.forward,.backward,.backward,.one true,.one true,.forward] := rfl
  rw [hg,List.ofFn_eq_map]
  simp [twoStarWeakPairs,GapRule.weakDirection,List.finRange_succ]

private theorem domainZero_weak_get {V : Type*} (b : DomainZeroBlocks V) {i : Nat} (hi : i < 5) :
    ((twoStarWeakPairs domainZeroCert.growth (List.ofFn b.gap))[i]?.map Prod.snd) =
      some (b.gap (domainZeroWeakBlock i)) := by
  rw [domainZero_weak_gaps]
  interval_cases i <;> rfl

private theorem domainZero_lookup_first {V : Type*} (b : DomainZeroBlocks V) {i : Nat} (hi : i < 5) :
    twoStarBoundaryLookup b.anchors (twoStarWeakPairs domainZeroCert.growth (List.ofFn b.gap)) (.first i) =
      (b.gap (domainZeroWeakBlock i)).head? := by
  simp only [twoStarBoundaryLookup,twoStarLookup,TwoStarMark.boundaryAddress,List.getElem?_map,
    domainZero_weak_get b hi,List.head?_eq_getElem?,Option.bind_some]

private theorem domainZero_lookup_last {V : Type*} (b : DomainZeroBlocks V) {i : Nat} (hi : i < 5) :
    twoStarBoundaryLookup b.anchors (twoStarWeakPairs domainZeroCert.growth (List.ofFn b.gap)) (.last i) =
      (b.gap (domainZeroWeakBlock i)).getLast? := by
  have hg := domainZero_weak_get b hi
  have he : ((twoStarWeakPairs domainZeroCert.growth (List.ofFn b.gap))[i]?.map fun p =>
      p.2.length) = some (b.gap (domainZeroWeakBlock i)).length := by
    have h := congrArg (Option.map List.length) hg
    simpa only [Option.map_map,Option.map_some,Function.comp_def] using h
  simp only [twoStarBoundaryLookup,twoStarLookup,TwoStarMark.boundaryAddress,List.getElem?_map,
    hg,he,List.getLast?_eq_getElem?,Option.bind_some,Option.getD_some]

private theorem DomainZeroCut.anchor_value {V : Type*} (r : DomainZeroCut V) (b : DomainZeroBlocks V)
    {i : Nat} (hi : i < 14) : b.anchors[i]? = some (r.mark b i) := by
  interval_cases i <;> rfl

private theorem DomainZeroCut.realizes_aux {V : Type*} (r : DomainZeroCut V) (b : DomainZeroBlocks V)
    {G : SimpleGraph V} {s t : V} {m : DomainZeroModel} {key : List TwoStarArm}
    (hv : m.KeyValid key) (hs : b.anchors[8]? = some s) (ht : b.anchors[5]? = some t)
    (hArms : ∀ a ∈ key, G.Adj (starCenter s t a.1) (r.mark b (domainZeroArmId a.2))) :
    ∀ a z, (a,z) ∈ m.auxiliaryMarks → G.Adj (r.mark b a.val) (r.mark b z.val) := by
  intro a z he
  have hh := List.all_eq_true.mp hv.2.2 (a,z) he
  obtain ⟨arm,ha,he⟩ := List.mem_map.mp (List.contains_iff_mem.mp hh)
  have hs' : r.mark b 8 = s := Option.some.inj ((r.anchor_value b (by decide : 8 < 14)).symm.trans hs)
  have ht' : r.mark b 5 = t := Option.some.inj ((r.anchor_value b (by decide : 5 < 14)).symm.trans ht)
  have hp := hArms arm ha
  have hc : r.mark b (if arm.1 then 5 else 8) = starCenter s t arm.1 := by
    cases arm.1 <;> assumption
  rw [← hc] at hp
  rcases Sym2.eq_iff.mp he with he | he
  · simpa only [he.1,he.2] using hp
  · simpa only [he.1,he.2] using G.adj_symm hp

private theorem exists_physical_boundary_cut {V : Type*} (b : DomainZeroBlocks V)
    {G : SimpleGraph V} {s t : V} {m : DomainZeroModel} {key : List TwoStarArm}
    (hv : m.KeyValid key)
    (hBoundary : ∀ a ∈ key, match a.2 with
      | .anchor _ | .first _ | .last _ => True
      | _ => False)
    (hArms : ∀ a ∈ key, ∃ v,
      twoStarBoundaryLookup b.anchors (twoStarWeakPairs domainZeroCert.growth (List.ofFn b.gap))
        a.2 = some v ∧ G.Adj (starCenter s t a.1) v) :
    ∃ r : DomainZeroCut V, r.Fits b m.split ∧
      ∀ a ∈ key, G.Adj (starCenter s t a.1) (r.mark b (domainZeroArmId a.2)) := by
  have hvalid (a : TwoStarArm) (ha : a ∈ key) : domainZeroArmValid m.split a.2 :=
    of_decide_eq_true (List.all_eq_true.mp hv.2.1 a ha)
  have hAnchor (r : DomainZeroCut V) (a : TwoStarArm) (ha : a ∈ key) {i : Nat}
      (he : a.2 = .anchor i) : G.Adj (starCenter s t a.1) (r.mark b (domainZeroArmId a.2)) := by
    obtain ⟨v,hv,hAdj⟩ := hArms a ha
    have hi := hvalid a ha
    rw [he] at hi hv ⊢
    change b.anchors[i]? = some v at hv
    rw [r.anchor_value b hi] at hv
    exact Option.some.inj hv ▸ hAdj
  let dummy := b.left 0
  rcases hv.1 with hPlain | hMarked
  · let r : DomainZeroCut V := ⟨[],dummy,dummy,[]⟩
    refine ⟨r,by simp [hPlain,DomainZeroCut.Fits],?_⟩
    intro a ha
    have h := hvalid a ha
    have hB := hBoundary a ha
    cases he : a.2 with
    | anchor i => simpa only [he] using hAnchor r a ha he
    | first i | last i => simp [he,hPlain,domainZeroArmValid] at h
    | interior i | consecutive i _ => simp [he] at hB
  · obtain ⟨a,ha,hshape⟩ := List.mem_filterMap.mp hMarked
    have h := hvalid a ha
    have hb := hBoundary a ha
    cases he : a.2 with
    | anchor i => simp [he,domainZeroArmSplit] at hshape
    | interior i | consecutive i _ => simp [he] at hb
    | first i =>
      rw [he] at h
      have hi := h.1
      obtain ⟨v,hLookup,_⟩ := hArms a ha
      rw [he,domainZero_lookup_first b hi] at hLookup
      have hgap : b.gap (domainZeroWeakBlock i) = v :: (b.gap (domainZeroWeakBlock i)).tail := by
        cases hw : b.gap (domainZeroWeakBlock i) with
        | nil => simp [hw] at hLookup
        | cons x tail => simp [hw] at hLookup; exact congrArg (fun w => w :: tail) hLookup
      let r : DomainZeroCut V := ⟨[],v,dummy,(b.gap (domainZeroWeakBlock i)).tail⟩
      have hs : m.split = .first (domainZeroWeakBlock i) := by simpa [he,domainZeroArmSplit] using hshape.symm
      refine ⟨r,by simpa only [hs,DomainZeroCut.Fits,r] using hgap,?_⟩
      intro a' ha'
      have ht := hvalid a' ha'
      have hb' := hBoundary a' ha'
      cases hed : a'.2 with
      | anchor j => simpa only [hed] using hAnchor r a' ha' hed
      | last j => simp [hed,hs,domainZeroArmValid] at ht
      | interior j | consecutive j _ => simp [hed] at hb'
      | first j =>
        rw [hed] at ht
        obtain ⟨hj,hj'⟩ := ht
        rw [hs,DomainZeroSplit.first.injEq] at hj'
        obtain ⟨w,hw,hadj⟩ := hArms a' ha'
        rw [hed,domainZero_lookup_first b hj,← hj',hLookup] at hw
        simpa [hed,domainZeroArmId,DomainZeroCut.mark,r,← Option.some.inj hw] using hadj
    | last i =>
      rw [he] at h
      have hi := h.1
      obtain ⟨v,hLookup,_⟩ := hArms a ha
      rw [he,domainZero_lookup_last b hi] at hLookup
      have hgap : b.gap (domainZeroWeakBlock i) = (b.gap (domainZeroWeakBlock i)).dropLast ++ [v] := by
        have hne : b.gap (domainZeroWeakBlock i) ≠ [] := by intro hw; simp [hw] at hLookup
        rw [List.getLast?_eq_some_getLast hne] at hLookup
        rw [← Option.some.inj hLookup,List.dropLast_append_getLast]
      let r : DomainZeroCut V := ⟨(b.gap (domainZeroWeakBlock i)).dropLast,v,dummy,[]⟩
      have hs : m.split = .last (domainZeroWeakBlock i) := by simpa [he,domainZeroArmSplit] using hshape.symm
      refine ⟨r,by simpa only [hs,DomainZeroCut.Fits,r] using hgap,?_⟩
      intro a' ha'
      have ht := hvalid a' ha'
      have hb' := hBoundary a' ha'
      cases hed : a'.2 with
      | anchor j => simpa only [hed] using hAnchor r a' ha' hed
      | first j => simp [hed,hs,domainZeroArmValid] at ht
      | interior j | consecutive j _ => simp [hed] at hb'
      | last j =>
        rw [hed] at ht
        obtain ⟨hj,hj'⟩ := ht
        rw [hs,DomainZeroSplit.last.injEq] at hj'
        obtain ⟨w,hw,hadj⟩ := hArms a' ha'
        rw [hed,domainZero_lookup_last b hj,← hj',hLookup] at hw
        simpa [hed,domainZeroArmId,DomainZeroCut.mark,r,← Option.some.inj hw] using hadj

private theorem domainZero_growth_pair_cut {V : Type*} (b : DomainZeroBlocks V) (i : Fin 7)
    {G : SimpleGraph V} {s t : V} {m : DomainZeroModel} {key : List TwoStarArm}
    (hv : m.KeyValid key) (side : Bool) (j : Fin ((b.gap i).length - 1))
    (hkey : ∀ a : TwoStarArm,
      a ∈ key ↔ a ∈ [(side,.consecutive i.val false),(!side,.consecutive i.val true)])
    (h0 : G.Adj (starCenter s t side) ((b.gap i)[j.val]'(by have := j.isLt; omega)))
    (h1 : G.Adj (starCenter s t (!side)) ((b.gap i)[j.val+1]'(by have := j.isLt; omega))) :
    ∃ r : DomainZeroCut V, r.Fits b m.split ∧
      ∀ a ∈ key, G.Adj (starCenter s t a.1) (r.mark b (domainZeroArmId a.2)) := by
  have hj := j.isLt
  let g := b.gap i
  change j.val < g.length - 1 at hj
  have hn₁ : j.val < g.length := by omega
  have hn₂ : j.val + 1 < g.length := by omega
  let r : DomainZeroCut V := ⟨g.take j.val,g[j.val]'hn₁,g[j.val+1]'hn₂,
    g.drop (j.val+2)⟩
  have hi : Fin.ofNat 7 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hShape : domainZeroArmValid m.split (.consecutive i.val false) :=
    of_decide_eq_true (List.all_eq_true.mp hv.2.1
    (side,.consecutive i.val false) ((hkey _).mpr (by simp)))
  have he := hShape.2
  change m.split = .consecutive (Fin.ofNat 7 i.val) at he
  rw [hi] at he
  refine ⟨r,?_ ,?_⟩
  · rw [he]
    change g = g.take j.val ++ g[j.val]'hn₁ :: g[j.val+1]'hn₂ :: g.drop (j.val+2)
    calc
      g = g.take j.val ++ g.drop j.val := (List.take_append_drop _ _).symm
      _ = _ := by
        rw [List.drop_eq_getElem_cons hn₁,List.drop_eq_getElem_cons hn₂]
  · intro a ha
    rcases (by simpa using (hkey a).mp ha :
      a = (side,.consecutive i.val false) ∨ a = (!side,.consecutive i.val true)) with rfl | rfl
    · exact h0
    · exact h1

private theorem exists_physical_growth_cut {V : Type*} (b : DomainZeroBlocks V)
    {G : SimpleGraph V} {s t : V} {m : DomainZeroModel} {key : List TwoStarArm}
    (hv : m.KeyValid key) (i : Fin 7) {rule : GapRule} (hNoSame : rule ≠ .same)
    {A : Finset (StarIncidence V)}
    (hA : A ∈ gapCandidates rule (fun j : Fin (b.gap i).length => (b.gap i)[j.val]))
    (hKey : key = TwoStarDomainCert.growthPattern i.val rule ∨
      key = (TwoStarDomainCert.growthPattern i.val rule).reverse)
    (hArms : ∀ u ∈ A, G.Adj (starCenter s t u.1) u.2) :
    ∃ r : DomainZeroCut V, r.Fits b m.split ∧
      ∀ a ∈ key, G.Adj (starCenter s t a.1) (r.mark b (domainZeroArmId a.2)) := by
  have hc (a : TwoStarArm) : a ∈ key ↔ a ∈ TwoStarDomainCert.growthPattern i.val rule := by
    rcases hKey with h | h <;> simp [h]
  cases rule with
  | same => exact (hNoSame rfl).elim
  | one side =>
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hA
    let g := b.gap i
    let r : DomainZeroCut V := ⟨g.take j.val,g[j.val],g[j.val],g.drop (j.val+1)⟩
    have hi : Fin.ofNat 7 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have hShape : domainZeroArmValid m.split (.interior i.val) :=
      of_decide_eq_true (List.all_eq_true.mp hv.2.1
      (side,.interior i.val) ((hc _).mpr (by simp [TwoStarDomainCert.growthPattern])))
    have he := hShape.2
    change m.split = .interior (Fin.ofNat 7 i.val) at he
    rw [hi] at he
    refine ⟨r,?_,?_⟩
    · rw [he]
      change g = g.take j.val ++ g[j.val] :: g.drop (j.val+1)
      rw [← List.drop_eq_getElem_cons j.isLt,List.take_append_drop]
    · intro a ha
      have h := (hc a).mp ha
      simp [TwoStarDomainCert.growthPattern] at h
      subst a
      exact hArms _ (Finset.mem_singleton_self _)
  | forward =>
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hA
    exact domainZero_growth_pair_cut b i hv false j hc
      (hArms _ (Finset.mem_insert_self _ _)) (hArms _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  | backward =>
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hA
    exact domainZero_growth_pair_cut b i hv true j hc
      (hArms _ (Finset.mem_insert_self _ _)) (hArms _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

private theorem bijective_labels_of_spanning_order {A V : Type*} {q : List A} (f : A → V)
    (hn : q.Nodup) (ha : ∀ a, a ∈ q) (hm : (q.map f).Nodup) (hv : ∀ v, v ∈ q.map f) :
    Function.Bijective f := by
  refine ⟨fun x y he => (List.nodup_map_iff_inj_on hn).mp hm x (ha x) y (ha y) he,?_⟩
  intro v
  obtain ⟨a,_,he⟩ := List.mem_map.mp (hv v)
  exact ⟨a,he⟩

private theorem DomainZeroModel.apply_on_cut {m : DomainZeroModel} (hm : m ∈ domainZeroModels)
    {V : Type*} [Fintype V] (b : DomainZeroBlocks V) (r : DomainZeroCut V) (hr : r.Fits b m.split)
    {G : SimpleGraph V}
    (hSource : IsHamCycle G (List.ofFn b.block).flatten)
    (hTarget : IsHamCycle G (domainZeroTargetOrder (List.ofFn b.block)))
    (hAux : ∀ a z, (a,z) ∈ m.auxiliaryMarks → G.Adj (r.mark b a.val) (r.mark b z.val))
    (hOrder : ∀ q : m.Gap → Nat,
      (expandGapOrder q m.sourceTokens).Nodup ∧ ∀ x, x ∈ expandGapOrder q m.sourceTokens)
    (hTransport : ∀ (q : m.Gap → Nat) (e : m.Vertex q ≃ V),
      IsHamCycle G ((expandGapOrder q m.sourceTokens).map e) →
      IsHamCycle G ((expandGapOrder q m.targetTokens).map e) →
      (∀ a z, (a,z) ∈ m.auxiliaryMarks → G.Adj (e (.inl a)) (e (.inl z))) →
      LocalCertificate G ((expandGapOrder q m.sourceTokens).map e)
        ((expandGapOrder q m.targetTokens).map e) 7) :
    LocalCertificate G (List.ofFn b.block).flatten (domainZeroTargetOrder (List.ofFn b.block)) 7 := by
  let mark := fun a : m.Mark => r.mark b a.val
  let gaps := fun i : m.Gap => r.read b (domainZeroGapPiece m.split i.val)
  let q : m.Gap → Nat := fun i => (gaps i).length
  let f : m.Vertex q → V := labelGapLayout mark gaps
  obtain ⟨hs,ht⟩ := m.read_physical_orders hm hr
  have hEqH : (expandGapOrder q m.sourceTokens).map f = (List.ofFn b.block).flatten :=
    (expandGapOrder_map_layout mark gaps m.sourceTokens).trans hs
  have hEqC : (expandGapOrder q m.targetTokens).map f = domainZeroTargetOrder (List.ofFn b.block) :=
    (expandGapOrder_map_layout mark gaps m.targetTokens).trans ht
  let e := Equiv.ofBijective f (bijective_labels_of_spanning_order f (hOrder q).1 (hOrder q).2
    (hEqH.symm ▸ hSource.1.1) (hEqH.symm ▸ hSource.1.2.1))
  have hc := hTransport q e (hEqH.symm ▸ hSource) (hEqC.symm ▸ hTarget) hAux
  change LocalCertificate G ((expandGapOrder q m.sourceTokens).map f)
    ((expandGapOrder q m.targetTokens).map f) 7 at hc
  rwa [hEqH,hEqC] at hc

/-- Realize a selected finite model in the physical layout, using the
positions returned by the Two-Star counting theorem. -/
theorem domainZero_certificate_of_verified_models
    {V : Type*} [Fintype V] {G : SimpleGraph V} {H C : List V} {k : Nat}
    (d : BlockDecomp G H C k) (hH : IsHamCycle G H) (hC : IsHamCycle G C)
    (hDirac : IsDirac G) (hFit : DomainZeroCompatible d)
    (hChecked : checkTwoStarDomainCert domainZeroCert = true)
    (hOrder : ∀ m ∈ domainZeroModels, ∀ q : m.Gap → Nat,
      (expandGapOrder q m.sourceTokens).Nodup ∧ ∀ x, x ∈ expandGapOrder q m.sourceTokens)
    (hTransport : ∀ m ∈ domainZeroModels, ∀ (q : m.Gap → Nat) (e : m.Vertex q ≃ V),
      IsHamCycle G ((expandGapOrder q m.sourceTokens).map e) →
      IsHamCycle G ((expandGapOrder q m.targetTokens).map e) →
      (∀ a z, (a,z) ∈ m.auxiliaryMarks → G.Adj (e (.inl a)) (e (.inl z))) →
      LocalCertificate G ((expandGapOrder q m.sourceTokens).map e)
        ((expandGapOrder q m.targetTokens).map e) 7) :
    LocalCertificate G H C k := by
  classical
  obtain ⟨b,hBlocks⟩ := domainZero_normalize_blocks d hFit.1
  have hk : k = 7 := by rw [← d.count,hBlocks,List.length_ofFn]
  have hEqH : (List.ofFn b.block).flatten = H.rotate d.start := by rw [← hBlocks,d.flatten_eq]
  have hSrc : IsHamCycle G (List.ofFn b.block).flatten := hEqH.symm ▸ hH.rotate d.start
  have hTgt : IsHamCycle G (domainZeroTargetOrder (List.ofFn b.block)) ∧
      cycleEdgeFinset (domainZeroTargetOrder (List.ofFn b.block)) = cycleEdgeFinset C := by
    rw [← hBlocks]
    obtain ⟨rot,hr | hr⟩ := hFit.2
    · rw [← hr]
      exact ⟨hC.rotate rot,cycleEdgeFinset_rotate _ _⟩
    · rw [← hr]
      exact ⟨hC.reverse.rotate rot,(cycleEdgeFinset_rotate _ _).trans (cycleEdgeFinset_reverse _)⟩
  have hReal := exists_realized_candidate_with_layout d hH hDirac domainZeroCert hChecked hFit.1
  dsimp only at hReal
  rw [hBlocks,domainZero_partition_anchors,domainZero_partition_gaps] at hReal
  obtain ⟨s,t,hs,ht,hCandidate⟩ := hReal
  have hCert (key : List TwoStarArm) (hkey : key ∈ domainZeroCert.models)
      (hCut : ∀ m ∈ domainZeroModels, key ∈ m.keys → ∃ r : DomainZeroCut V,
        r.Fits b m.split ∧ ∀ a ∈ key, G.Adj (starCenter s t a.1) (r.mark b (domainZeroArmId a.2))) :
      LocalCertificate G H C k := by
    have htable : domainZeroCert.models = domainZeroModels.flatMap DomainZeroModel.keys := rfl
    obtain ⟨m,hm,hKeyModel⟩ := List.mem_flatMap.mp (htable ▸ hkey)
    obtain ⟨r,hr,hArms⟩ := hCut m hm hKeyModel
    have hAux := r.realizes_aux b (m.keyValid_of_mem hm hKeyModel) hs ht hArms
    have hc := m.apply_on_cut hm b r hr hSrc hTgt.1 hAux (hOrder m hm) (hTransport m hm)
    rw [hk]
    exact hc.of_cycle_edges (by rw [hEqH,cycleEdgeFinset_rotate]) hTgt.2
  rcases hCandidate with hGrowth | hBoundary
  · obtain ⟨i,A,hA,key,hKey,hPattern,hArms⟩ := hGrowth
    apply hCert key hKey
    intro m hm hKeyModel
    let spec := domainZeroCert.growth.zip (List.ofFn b.gap)
    have hg : domainZeroCert.growth = [.forward,.forward,.backward,.backward,.one true,.one true,.forward] := rfl
    have he : spec.length = 7 := by simp [spec,hg]
    have hi : i.val < 7 := Eq.mp (congrArg (fun n => i.val < n) he) i.isLt
    let j : Fin 7 := ⟨i.val,hi⟩
    let rule (j : Fin 7) := domainZeroCert.growth[j.val]'(by simpa only [hg,List.length_cons,List.length_nil] using j.isLt)
    have hNoSame (l : Fin 7) : rule l ≠ .same := by
      fin_cases l <;> intro hf <;> cases hf
    have hPair : (spec[i.val]'i.isLt) = (rule j,b.gap j) := by
      change ((domainZeroCert.growth.zip (List.ofFn b.gap))[i.val]'i.isLt) = (rule j,b.gap j)
      rw [List.getElem_zip,List.getElem_ofFn]
    let family (p : GapRule × List V) :=
      gapCandidates p.1 (fun l : Fin p.2.length => p.2[l.val])
    have hA' : A ∈ family (spec[i.val]'i.isLt) := hA
    rw [hPair] at hA'
    change key = TwoStarDomainCert.growthPattern i.val (spec[i.val]'i.isLt).1 ∨
      key = (TwoStarDomainCert.growthPattern i.val (spec[i.val]'i.isLt).1).reverse at hPattern
    rw [hPair] at hPattern
    exact exists_physical_growth_cut b (m.keyValid_of_mem hm hKeyModel) j (hNoSame j)
      hA' hPattern hArms
  · obtain ⟨row,hRow,key,hKey,hInRow,hArms⟩ := hBoundary
    apply hCert key hKey
    intro m hm hKeyModel
    have hRows := hChecked
    simp only [checkTwoStarDomainCert,Bool.and_eq_true,List.all_eq_true] at hRows
    have hCheckedRow := hRows.2 row hRow
    have hKind (a : TwoStarArm) (ha : a ∈ key) :
        match a.2 with | .anchor _ | .first _ | .last _ => True | _ => False := by
      obtain ⟨as,hm,ha'⟩ : ∃ as ∈ row.candidates, a ∈ as :=
        hInRow.elim (fun h => ⟨key,h,ha⟩) (fun h => ⟨key.reverse,h,List.mem_reverse.mpr ha⟩)
      have hPool := (checkTwoStarRow_candidate domainZeroCert row hCheckedRow hm).2.1 a ha'
      cases he : a.2 <;> simp [checkTwoStarPool,he] at hPool ⊢
    exact exists_physical_boundary_cut b (m.keyValid_of_mem hm hKeyModel) hKind hArms

/-- Exercise the actual consecutive-growth interpretation. The selected
vertices are 1 and 2 at the beginning of a gap of length five. The other
gaps have lengths two and zero. -/
theorem domainZero_growth_position_regression :
    ∃ before after : List Nat, [1,2,3,4,5] = before ++ 1 :: 2 :: after := by
  let b : DomainZeroBlocks Nat :=
    ⟨fun i => 10*i.val,fun i => 10*i.val+9,
      fun i => if i = 0 then [1,2,3,4,5] else if i = 1 then [11,12] else []⟩
  let m := domainZeroModels[19]
  let key := (TwoStarDomainCert.growthPattern 0 .forward).reverse
  let G := listedSupport ([s(40,1),s(29,2)] : List (Sym2 Nat))
  let _ : DecidableEq Nat := Classical.decEq Nat
  let A : Finset (StarIncidence Nat) := {(false,1),(true,2)}
  have hm : m ∈ domainZeroModels := List.getElem_mem _
  have hk : key ∈ m.keys := by
    change [(true,TwoStarMark.consecutive 0 true),(false,TwoStarMark.consecutive 0 false)] ∈
      [[(true,TwoStarMark.consecutive 0 true),(false,TwoStarMark.consecutive 0 false)]]
    simp
  have hA : A ∈ gapCandidates .forward (fun j : Fin (b.gap 0).length => (b.gap 0)[j.val]) :=
    Finset.mem_image.mpr ⟨⟨0,by change 0 < 4; decide⟩,Finset.mem_univ _,rfl⟩
  have hAdj (u : StarIncidence Nat) (hu : u ∈ A) : G.Adj (starCenter 40 29 u.1) u.2 := by
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ⟨by change (40 : Nat) ≠ 1; omega,List.mem_cons.mpr (Or.inl rfl)⟩
    · obtain rfl := Finset.mem_singleton.mp hu
      exact ⟨by change (29 : Nat) ≠ 2; omega,List.mem_cons.mpr
        (Or.inr (List.mem_singleton.mpr rfl))⟩
  obtain ⟨cut,hFit,hArms⟩ :=
    exists_physical_growth_cut b (m.keyValid_of_mem hm hk) 0 (by intro h; cases h) hA (Or.inr rfl) hAdj
  have h₁ := hArms (false,.consecutive 0 false) (by simp [key,TwoStarDomainCert.growthPattern])
  have h₂ := hArms (true,.consecutive 0 true) (by simp [key,TwoStarDomainCert.growthPattern])
  have he₁ : cut.first = 1 := by
    have hx : s((40 : Nat),cut.first) ∈ ([s(40,1),s(29,2)] : List (Sym2 Nat)) := h₁.2
    simp only [List.mem_cons,List.not_mem_nil,or_false,Sym2.eq_iff] at hx
    omega
  have he₂ : cut.second = 2 := by
    have hx : s((29 : Nat),cut.second) ∈ ([s(40,1),s(29,2)] : List (Sym2 Nat)) := h₂.2
    simp only [List.mem_cons,List.not_mem_nil,or_false,Sym2.eq_iff] at hx
    omega
  change [1,2,3,4,5] = cut.before ++ cut.first :: cut.second :: cut.after at hFit
  exact ⟨cut.before,cut.after,by simpa only [he₁,he₂] using hFit⟩

end Kazazi

#print axioms Kazazi.domainZeroTargetOrder
#print axioms Kazazi.DomainZeroCompatible
#print axioms Kazazi.domainZero_certificate_of_verified_models
#print axioms Kazazi.exists_physical_boundary_cut
#print axioms Kazazi.exists_physical_growth_cut
#print axioms Kazazi.domainZero_growth_position_regression
