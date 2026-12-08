import KazaziFourBudget
import KazaziFourSquares

namespace Kazazi.FourSwitch

structure SquareFrame (V : Type*) where
  left : Fin 4 → V
  right : Fin 4 → V
  interior : Fin 4 → List V

def SquareFrame.part {V : Type*} (f : SquareFrame V) (i : Fin 4) :=
  f.left i :: (f.interior i ++ [f.right i])

def SquareFrame.h {V : Type*} (f : SquareFrame V) := f.part 0 ++ f.part 1 ++ f.part 2 ++ f.part 3
def SquareFrame.c {V : Type*} (f : SquareFrame V) := f.part 0 ++ f.part 3 ++ f.part 2 ++ f.part 1

theorem squareModel_transport {m : MarkedRouteModel} (hm : m ∈ squareModels)
    {V : Type*} [Fintype V] {G : SimpleGraph V} (mark : m.Mark → V) (gap : m.Gap → List V)
    (hH : IsHamCycle G (m.sourceTokens.flatMap (readGapToken mark gap)))
    (hC : IsHamCycle G (m.targetTokens.flatMap (readGapToken mark gap)))
    (ha : ∀ a b, (a,b) ∈ m.auxiliaryMarks → G.Adj (mark a) (mark b)) :
    LocalCertificate G (m.sourceTokens.flatMap (readGapToken mark gap))
      (m.targetTokens.flatMap (readGapToken mark gap)) m.cost :=
  m.transport_layout (List.all_eq_true.mp squareModels_geometry _ hm)
    (List.all_eq_true.mp squareModels_route _ hm) mark gap hH hC ha

theorem shortBlock_physical {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : SquareFrame V) (hz : f.interior 0 = [])
    (hH : IsHamCycle G f.h) (hC : IsHamCycle G f.c) :
    LocalCertificate G f.h f.c 4 := by
  let mark : shortBlock.Mark → V := ![f.left 0,f.right 0,f.left 1,f.right 1,f.left 2,f.right 2,f.left 3,f.right 3]
  let gap : shortBlock.Gap → List V := ![f.interior 1,f.interior 2,f.interior 3]
  have hm : shortBlock ∈ squareModels := List.getElem_mem (show 0 < squareModels.length by decide)
  have hh : shortBlock.sourceTokens.flatMap (readGapToken mark gap) = f.h := by
    simp [MarkedRouteModel.sourceTokens,shortBlock,gapTourTokens,readGapToken,mark,gap,
      SquareFrame.h,SquareFrame.part,hz,List.append_assoc]
  have hc : shortBlock.targetTokens.flatMap (readGapToken mark gap) = f.c := by
    simp [MarkedRouteModel.targetTokens,shortBlock,gapTourTokens,readGapToken,mark,gap,
      SquareFrame.c,SquareFrame.part,hz,List.append_assoc]
  have aux : ∀ i j, (i,j) ∈ shortBlock.auxiliaryMarks → G.Adj (mark i) (mark j) := by
    intro i j hij
    exact (List.not_mem_nil hij).elim
  have hit := squareModel_transport hm mark gap (hh.symm ▸ hH) (hc.symm ▸ hC) aux
  rwa [hh,hc] at hit

theorem central1_02_physical {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : SquareFrame V) (z : V) (hz : f.interior 0 = [z])
    (hH : IsHamCycle G f.h) (hC : IsHamCycle G f.c) (ha : G.Adj z (f.left 1)) :
    LocalCertificate G f.h f.c 4 := by
  let mark : central1_02.Mark → V := ![f.left 0,z,f.right 0,f.left 1,f.right 1,f.left 2,f.right 2,f.left 3,f.right 3]
  let gap : central1_02.Gap → List V := ![f.interior 1,f.interior 2,f.interior 3]
  have hm : central1_02 ∈ squareModels := List.getElem_mem (show 1 < squareModels.length by decide)
  have hh : central1_02.sourceTokens.flatMap (readGapToken mark gap) = f.h := by
    simp [MarkedRouteModel.sourceTokens,central1_02,gapTourTokens,readGapToken,mark,gap,
      SquareFrame.h,SquareFrame.part,hz,List.append_assoc]
  have hc : central1_02.targetTokens.flatMap (readGapToken mark gap) = f.c := by
    simp [MarkedRouteModel.targetTokens,central1_02,gapTourTokens,readGapToken,mark,gap,
      SquareFrame.c,SquareFrame.part,hz,List.append_assoc]
  have aux : ∀ i j, (i,j) ∈ central1_02.auxiliaryMarks → G.Adj (mark i) (mark j) := by
    intro i j hij
    change (i,j) ∈ [(⟨1,by decide⟩,⟨3,by decide⟩)] at hij
    obtain ⟨hi,hj⟩ := Prod.mk.inj (List.mem_singleton.mp hij)
    subst i j
    exact ha
  have hit := squareModel_transport hm mark gap (hh.symm ▸ hH) (hc.symm ▸ hC) aux
  rwa [hh,hc] at hit

theorem central1_20_physical {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : SquareFrame V) (z : V) (hz : f.interior 0 = [z])
    (hH : IsHamCycle G f.h) (hC : IsHamCycle G f.c) (ha : G.Adj z (f.right 1)) :
    LocalCertificate G f.h f.c 4 := by
  let mark : central1_20.Mark → V := ![f.left 0,z,f.right 0,f.left 1,f.right 1,f.left 2,f.right 2,f.left 3,f.right 3]
  let gap : central1_20.Gap → List V := ![f.interior 1,f.interior 2,f.interior 3]
  have hm : central1_20 ∈ squareModels := List.getElem_mem (show 2 < squareModels.length by decide)
  have hh : central1_20.sourceTokens.flatMap (readGapToken mark gap) = f.h := by
    simp [MarkedRouteModel.sourceTokens,central1_20,gapTourTokens,readGapToken,mark,gap,
      SquareFrame.h,SquareFrame.part,hz,List.append_assoc]
  have hc : central1_20.targetTokens.flatMap (readGapToken mark gap) = f.c := by
    simp [MarkedRouteModel.targetTokens,central1_20,gapTourTokens,readGapToken,mark,gap,
      SquareFrame.c,SquareFrame.part,hz,List.append_assoc]
  have aux : ∀ i j, (i,j) ∈ central1_20.auxiliaryMarks → G.Adj (mark i) (mark j) := by
    intro i j hij
    change (i,j) ∈ [(⟨1,by decide⟩,⟨4,by decide⟩)] at hij
    obtain ⟨hi,hj⟩ := Prod.mk.inj (List.mem_singleton.mp hij)
    subst i j
    exact ha
  have hit := squareModel_transport hm mark gap (hh.symm ▸ hH) (hc.symm ▸ hC) aux
  rwa [hh,hc] at hit

theorem central1_22_physical {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : SquareFrame V) (z v : V) (before after : List V) (hz : f.interior 0 = [z])
    (hv : f.interior 1 = before ++ v :: after)
    (hH : IsHamCycle G f.h) (hC : IsHamCycle G f.c) (ha : G.Adj z v) :
    LocalCertificate G f.h f.c 4 := by
  let mark : central1_22.Mark → V := ![f.left 0,z,f.right 0,f.left 1,v,f.right 1,f.left 2,f.right 2,f.left 3,f.right 3]
  let gap : central1_22.Gap → List V := ![before,after,f.interior 2,f.interior 3]
  have hm : central1_22 ∈ squareModels := List.getElem_mem (show 3 < squareModels.length by decide)
  have hh : central1_22.sourceTokens.flatMap (readGapToken mark gap) = f.h := by
    simp [MarkedRouteModel.sourceTokens,central1_22,gapTourTokens,readGapToken,mark,gap,
      SquareFrame.h,SquareFrame.part,hz,hv,List.append_assoc]
  have hc : central1_22.targetTokens.flatMap (readGapToken mark gap) = f.c := by
    simp [MarkedRouteModel.targetTokens,central1_22,gapTourTokens,readGapToken,mark,gap,
      SquareFrame.c,SquareFrame.part,hz,hv,List.append_assoc]
  have aux : ∀ i j, (i,j) ∈ central1_22.auxiliaryMarks → G.Adj (mark i) (mark j) := by
    intro i j hij
    change (i,j) ∈ [(⟨1,by decide⟩,⟨4,by decide⟩)] at hij
    obtain ⟨hi,hj⟩ := Prod.mk.inj (List.mem_singleton.mp hij)
    subst i j
    exact ha
  have hit := squareModel_transport hm mark gap (hh.symm ▸ hH) (hc.symm ▸ hC) aux
  rwa [hh,hc] at hit

theorem central2_02_physical {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : SquareFrame V) (z : V) (hz : f.interior 0 = [z])
    (hH : IsHamCycle G f.h) (hC : IsHamCycle G f.c) (ha : G.Adj z (f.left 2)) :
    LocalCertificate G f.h f.c 4 := by
  let mark : central2_02.Mark → V := ![f.left 0,z,f.right 0,f.left 1,f.right 1,f.left 2,f.right 2,f.left 3,f.right 3]
  let gap : central2_02.Gap → List V := ![f.interior 1,f.interior 2,f.interior 3]
  have hm : central2_02 ∈ squareModels := List.getElem_mem (show 4 < squareModels.length by decide)
  have hh : central2_02.sourceTokens.flatMap (readGapToken mark gap) = f.h := by
    simp [MarkedRouteModel.sourceTokens,central2_02,gapTourTokens,readGapToken,mark,gap,
      SquareFrame.h,SquareFrame.part,hz,List.append_assoc]
  have hc : central2_02.targetTokens.flatMap (readGapToken mark gap) = f.c := by
    simp [MarkedRouteModel.targetTokens,central2_02,gapTourTokens,readGapToken,mark,gap,
      SquareFrame.c,SquareFrame.part,hz,List.append_assoc]
  have aux : ∀ i j, (i,j) ∈ central2_02.auxiliaryMarks → G.Adj (mark i) (mark j) := by
    intro i j hij
    change (i,j) ∈ [(⟨1,by decide⟩,⟨5,by decide⟩)] at hij
    obtain ⟨hi,hj⟩ := Prod.mk.inj (List.mem_singleton.mp hij)
    subst i j
    exact ha
  have hit := squareModel_transport hm mark gap (hh.symm ▸ hH) (hc.symm ▸ hC) aux
  rwa [hh,hc] at hit

theorem central2_20_physical {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : SquareFrame V) (z : V) (hz : f.interior 0 = [z])
    (hH : IsHamCycle G f.h) (hC : IsHamCycle G f.c) (ha : G.Adj z (f.right 2)) :
    LocalCertificate G f.h f.c 4 := by
  let mark : central2_20.Mark → V := ![f.left 0,z,f.right 0,f.left 1,f.right 1,f.left 2,f.right 2,f.left 3,f.right 3]
  let gap : central2_20.Gap → List V := ![f.interior 1,f.interior 2,f.interior 3]
  have hm : central2_20 ∈ squareModels := List.getElem_mem (show 5 < squareModels.length by decide)
  have hh : central2_20.sourceTokens.flatMap (readGapToken mark gap) = f.h := by
    simp [MarkedRouteModel.sourceTokens,central2_20,gapTourTokens,readGapToken,mark,gap,
      SquareFrame.h,SquareFrame.part,hz,List.append_assoc]
  have hc : central2_20.targetTokens.flatMap (readGapToken mark gap) = f.c := by
    simp [MarkedRouteModel.targetTokens,central2_20,gapTourTokens,readGapToken,mark,gap,
      SquareFrame.c,SquareFrame.part,hz,List.append_assoc]
  have aux : ∀ i j, (i,j) ∈ central2_20.auxiliaryMarks → G.Adj (mark i) (mark j) := by
    intro i j hij
    change (i,j) ∈ [(⟨1,by decide⟩,⟨6,by decide⟩)] at hij
    obtain ⟨hi,hj⟩ := Prod.mk.inj (List.mem_singleton.mp hij)
    subst i j
    exact ha
  have hit := squareModel_transport hm mark gap (hh.symm ▸ hH) (hc.symm ▸ hC) aux
  rwa [hh,hc] at hit

theorem central2_22_physical {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : SquareFrame V) (z v : V) (before after : List V) (hz : f.interior 0 = [z])
    (hv : f.interior 2 = before ++ v :: after)
    (hH : IsHamCycle G f.h) (hC : IsHamCycle G f.c) (ha : G.Adj z v) :
    LocalCertificate G f.h f.c 4 := by
  let mark : central2_22.Mark → V := ![f.left 0,z,f.right 0,f.left 1,f.right 1,f.left 2,v,f.right 2,f.left 3,f.right 3]
  let gap : central2_22.Gap → List V := ![f.interior 1,before,after,f.interior 3]
  have hm : central2_22 ∈ squareModels := List.getElem_mem (show 6 < squareModels.length by decide)
  have hh : central2_22.sourceTokens.flatMap (readGapToken mark gap) = f.h := by
    simp [MarkedRouteModel.sourceTokens,central2_22,gapTourTokens,readGapToken,mark,gap,
      SquareFrame.h,SquareFrame.part,hz,hv,List.append_assoc]
  have hc : central2_22.targetTokens.flatMap (readGapToken mark gap) = f.c := by
    simp [MarkedRouteModel.targetTokens,central2_22,gapTourTokens,readGapToken,mark,gap,
      SquareFrame.c,SquareFrame.part,hz,hv,List.append_assoc]
  have aux : ∀ i j, (i,j) ∈ central2_22.auxiliaryMarks → G.Adj (mark i) (mark j) := by
    intro i j hij
    change (i,j) ∈ [(⟨1,by decide⟩,⟨6,by decide⟩)] at hij
    obtain ⟨hi,hj⟩ := Prod.mk.inj (List.mem_singleton.mp hij)
    subst i j
    exact ha
  have hit := squareModel_transport hm mark gap (hh.symm ▸ hH) (hc.symm ▸ hC) aux
  rwa [hh,hc] at hit

theorem central3_02_physical {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : SquareFrame V) (z : V) (hz : f.interior 0 = [z])
    (hH : IsHamCycle G f.h) (hC : IsHamCycle G f.c) (ha : G.Adj z (f.left 3)) :
    LocalCertificate G f.h f.c 4 := by
  let mark : central3_02.Mark → V := ![f.left 0,z,f.right 0,f.left 1,f.right 1,f.left 2,f.right 2,f.left 3,f.right 3]
  let gap : central3_02.Gap → List V := ![f.interior 1,f.interior 2,f.interior 3]
  have hm : central3_02 ∈ squareModels := List.getElem_mem (show 7 < squareModels.length by decide)
  have hh : central3_02.sourceTokens.flatMap (readGapToken mark gap) = f.h := by
    simp [MarkedRouteModel.sourceTokens,central3_02,gapTourTokens,readGapToken,mark,gap,
      SquareFrame.h,SquareFrame.part,hz,List.append_assoc]
  have hc : central3_02.targetTokens.flatMap (readGapToken mark gap) = f.c := by
    simp [MarkedRouteModel.targetTokens,central3_02,gapTourTokens,readGapToken,mark,gap,
      SquareFrame.c,SquareFrame.part,hz,List.append_assoc]
  have aux : ∀ i j, (i,j) ∈ central3_02.auxiliaryMarks → G.Adj (mark i) (mark j) := by
    intro i j hij
    change (i,j) ∈ [(⟨1,by decide⟩,⟨7,by decide⟩)] at hij
    obtain ⟨hi,hj⟩ := Prod.mk.inj (List.mem_singleton.mp hij)
    subst i j
    exact ha
  have hit := squareModel_transport hm mark gap (hh.symm ▸ hH) (hc.symm ▸ hC) aux
  rwa [hh,hc] at hit

theorem central3_20_physical {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : SquareFrame V) (z : V) (hz : f.interior 0 = [z])
    (hH : IsHamCycle G f.h) (hC : IsHamCycle G f.c) (ha : G.Adj z (f.right 3)) :
    LocalCertificate G f.h f.c 4 := by
  let mark : central3_20.Mark → V := ![f.left 0,z,f.right 0,f.left 1,f.right 1,f.left 2,f.right 2,f.left 3,f.right 3]
  let gap : central3_20.Gap → List V := ![f.interior 1,f.interior 2,f.interior 3]
  have hm : central3_20 ∈ squareModels := List.getElem_mem (show 8 < squareModels.length by decide)
  have hh : central3_20.sourceTokens.flatMap (readGapToken mark gap) = f.h := by
    simp [MarkedRouteModel.sourceTokens,central3_20,gapTourTokens,readGapToken,mark,gap,
      SquareFrame.h,SquareFrame.part,hz,List.append_assoc]
  have hc : central3_20.targetTokens.flatMap (readGapToken mark gap) = f.c := by
    simp [MarkedRouteModel.targetTokens,central3_20,gapTourTokens,readGapToken,mark,gap,
      SquareFrame.c,SquareFrame.part,hz,List.append_assoc]
  have aux : ∀ i j, (i,j) ∈ central3_20.auxiliaryMarks → G.Adj (mark i) (mark j) := by
    intro i j hij
    change (i,j) ∈ [(⟨1,by decide⟩,⟨8,by decide⟩)] at hij
    obtain ⟨hi,hj⟩ := Prod.mk.inj (List.mem_singleton.mp hij)
    subst i j
    exact ha
  have hit := squareModel_transport hm mark gap (hh.symm ▸ hH) (hc.symm ▸ hC) aux
  rwa [hh,hc] at hit

theorem central3_22_physical {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : SquareFrame V) (z v : V) (before after : List V) (hz : f.interior 0 = [z])
    (hv : f.interior 3 = before ++ v :: after)
    (hH : IsHamCycle G f.h) (hC : IsHamCycle G f.c) (ha : G.Adj z v) :
    LocalCertificate G f.h f.c 4 := by
  let mark : central3_22.Mark → V := ![f.left 0,z,f.right 0,f.left 1,f.right 1,f.left 2,f.right 2,f.left 3,v,f.right 3]
  let gap : central3_22.Gap → List V := ![f.interior 1,f.interior 2,before,after]
  have hm : central3_22 ∈ squareModels := List.getElem_mem (show 9 < squareModels.length by decide)
  have hh : central3_22.sourceTokens.flatMap (readGapToken mark gap) = f.h := by
    simp [MarkedRouteModel.sourceTokens,central3_22,gapTourTokens,readGapToken,mark,gap,
      SquareFrame.h,SquareFrame.part,hz,hv,List.append_assoc]
  have hc : central3_22.targetTokens.flatMap (readGapToken mark gap) = f.c := by
    simp [MarkedRouteModel.targetTokens,central3_22,gapTourTokens,readGapToken,mark,gap,
      SquareFrame.c,SquareFrame.part,hz,hv,List.append_assoc]
  have aux : ∀ i j, (i,j) ∈ central3_22.auxiliaryMarks → G.Adj (mark i) (mark j) := by
    intro i j hij
    change (i,j) ∈ [(⟨1,by decide⟩,⟨8,by decide⟩)] at hij
    obtain ⟨hi,hj⟩ := Prod.mk.inj (List.mem_singleton.mp hij)
    subst i j
    exact ha
  have hit := squareModel_transport hm mark gap (hh.symm ▸ hH) (hc.symm ▸ hC) aux
  rwa [hh,hc] at hit

/-- In the ordered exceptional class a three-vertex block forces a usable
external edge in the actual Dirac graph. All other interior lists are free. -/
theorem square_three_physical {V : Type*} [Fintype V] {G : SimpleGraph V} (f : SquareFrame V)
    (z : V) (hz : f.interior 0 = [z]) (hD : IsDirac G)
    (hH : IsHamCycle G f.h) (hC : IsHamCycle G f.c) : LocalCertificate G f.h f.c 4 := by
  classical
  let excl := (f.part 0).toFinset
  have hlen : 5 ≤ Fintype.card V := by
    rw [← hH.1.length_eq]
    simp [SquareFrame.h,SquareFrame.part,hz]
    omega
  have hexc : excl.card ≤ 3 := by
    have h := List.toFinset_card_le (f.part 0)
    simpa [excl,SquareFrame.part,hz] using h
  have hzin : z ∈ excl := by simp [excl,SquareFrame.part,hz]
  obtain ⟨y,hy,ha⟩ := exists_neighbor_outside_three hD z excl hexc hzin hlen
  have hit1 (hy : y ∈ f.part 1) : LocalCertificate G f.h f.c 4 := by
    simp only [SquareFrame.part,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hy
    rcases hy with he | hi | he
    · exact central1_02_physical f z hz hH hC (he ▸ ha)
    · obtain ⟨before,after,hv⟩ := List.append_of_mem hi
      exact central1_22_physical f z y before after hz hv hH hC ha
    · exact central1_20_physical f z hz hH hC (he ▸ ha)
  have hit2 (hy : y ∈ f.part 2) : LocalCertificate G f.h f.c 4 := by
    simp only [SquareFrame.part,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hy
    rcases hy with he | hi | he
    · exact central2_02_physical f z hz hH hC (he ▸ ha)
    · obtain ⟨before,after,hv⟩ := List.append_of_mem hi
      exact central2_22_physical f z y before after hz hv hH hC ha
    · exact central2_20_physical f z hz hH hC (he ▸ ha)
  have hit3 (hy : y ∈ f.part 3) : LocalCertificate G f.h f.c 4 := by
    simp only [SquareFrame.part,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hy
    rcases hy with he | hi | he
    · exact central3_02_physical f z hz hH hC (he ▸ ha)
    · obtain ⟨before,after,hv⟩ := List.append_of_mem hi
      exact central3_22_physical f z y before after hz hv hH hC ha
    · exact central3_20_physical f z hz hH hC (he ▸ ha)
  have hy' := hH.1.2.1 y
  simp only [SquareFrame.h,List.mem_append] at hy'
  rcases hy' with ((h | h) | h) | h
  · exact (hy (List.mem_toFinset.mpr h)).elim
  · exact hit1 h
  · exact hit2 h
  · exact hit3 h

end Kazazi.FourSwitch

#print axioms Kazazi.FourSwitch.shortBlock_physical
#print axioms Kazazi.FourSwitch.square_three_physical

#print axioms Kazazi.FourSwitch.squareModel_transport
