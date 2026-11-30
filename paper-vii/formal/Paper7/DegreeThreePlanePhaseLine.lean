import Paper7.DegreeThreePlaneDeckNames
import Paper7.DegreeThreePlaneLinkNames

/-! In a full crossing phase every link uses the physical marked slot
of its own distinct pair. The list consists precisely of the k+1
numbered pairs printed after k splits, starting and ending at the two
original line terminals. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace
open PlaneCross PlaneCross.Physical
open scoped Classical
variable {L:Type} {W:Wired L} {C:Code L}
def firstSlot (m a i:ℕ):ℕ:=if i=0 then a else m+4*(i-1)+2
def lastSlot (m b k i:ℕ):ℕ:=if i=k then b else m+4*i+1
def row (m a b k:ℕ) (i:Fin (k+1)):ℕ×ℕ:=(firstSlot m a i.val,lastSlot m b k i.val)
theorem first_addr (R:View W C) (tr:ℕ→L) (a:L) (k:ℕ) (na:∀j<k,tr j≠a) (i:Fin (k+1)):
    (deckCode C tr k).mark (Passage.from_ a i)=firstSlot C.m (C.mark a) i.val:=by
  refine Fin.cases ?_ (fun j=>?_) i
  · simp only [Passage.from_,Fin.cases_zero,firstSlot,Fin.val_zero];exact deck_keep R tr a k na
  · simp only [Passage.from_,Fin.cases_succ,firstSlot,Fin.val_succ,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,deck_shade R]
    rfl

theorem last_addr (R:View W C) (tr:ℕ→L) (b:L) (k:ℕ) (nb:∀j<k,tr j≠b) (i:Fin (k+1)):
    (deckCode C tr k).mark (Passage.to_ b i)=lastSlot C.m (C.mark b) k i.val:=by
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp only [Passage.to_,Fin.lastCases_last,lastSlot,Fin.val_last];exact deck_keep R tr b k nb
  · simp only [Passage.to_,Fin.lastCases_castSucc]
    rw [deck_shade R];change C.m+4*j.val+1=if j.val=k then _ else _
    rw [if_neg (Nat.ne_of_lt j.isLt)];rfl

theorem values_apart {m a b k:ℕ} (aa:a<m) (bb:b<m) (ne:a≠b) (i j:Fin (k+1)) (order:i<j):
    (row m a b k j).1≠(row m a b k i).1 ∧ (row m a b k j).1≠(row m a b k i).2 ∧
    (row m a b k j).2≠(row m a b k i).1 ∧ (row m a b k j).2≠(row m a b k i).2:=by
  have hi:=i.isLt;have hj:=j.isLt;change i.val<j.val at order
  dsimp only [row,firstSlot,lastSlot];split_ifs <;>omega

theorem line_coords (R:View W C) (tr:ℕ→L) (a b:L) (ne:a≠b) (k:ℕ)
    (na:∀j<k,tr j≠a) (nb:∀j<k,tr j≠b):
    coordinates (deckCode C tr k) (Passage.line k a b ne)=List.ofFn (row C.m (C.mark a) (C.mark b) k):=by
  let f:=fun j:Fin (k+1)=>(⟨(Passage.from_ a j,Passage.to_ b j),Passage.separate a b ne j⟩:Wired.Pair (Series.Labels L k))
  let M:=(deckCode C tr k).mark
  have left_ (j:Fin (k+1)):M (f j).val.1=(row C.m (C.mark a) (C.mark b) k j).1:=first_addr R tr a k na j
  have right_ (j:Fin (k+1)):M (f j).val.2=(row C.m (C.mark a) (C.mark b) k j).2:=last_addr R tr b k nb j
  have pairwise_ (i j:Fin (k+1)) (lt_:i<j):Disjoint (f i) (f j):=by
    obtain ⟨ff,fl,lf,ll⟩:=values_apart (mark_lt R a) (mark_lt R b) (fun eq=>ne (mark_inj R eq)) i j lt_
    exact ⟨fun eq=>ff ((left_ j).symm.trans ((congrArg M eq).trans (left_ i))),
      fun eq=>fl ((left_ j).symm.trans ((congrArg M eq).trans (right_ i))),
      fun eq=>lf ((right_ j).symm.trans ((congrArg M eq).trans (left_ i))),
      fun eq=>ll ((right_ j).symm.trans ((congrArg M eq).trans (right_ i)))⟩
  have sep:(List.ofFn f).Pairwise Disjoint:=by
    rw [List.pairwise_iff_getElem];intro i j hi hj order
    rw [List.getElem_ofFn,List.getElem_ofFn]
    exact pairwise_ _ _ order
  change coordinates (deckCode C tr k) (List.ofFn f)=_
  rw [coordinates_disjoint (deckView R tr k) _ sep,List.map_ofFn]
  apply congrArg List.ofFn;funext j;exact Prod.ext (left_ j) (right_ j)
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace.line_coords
