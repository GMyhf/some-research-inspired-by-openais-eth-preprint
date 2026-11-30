import Paper7.CircuitBlocksBoundaryEndpoints

namespace Paper7.CircuitBlocks.Boundary.Emit
open CircuitLanguages.Relativized SharedCircuit TruthCNF
open Source

def batchRows (n : ℕ) (f : ℕ→Bool) (payload : ℕ→List α):List α:=
  (List.range n).flatMap (fun i=>if f i then payload i else [])

theorem by_rank (n : ℕ) (f : ℕ→Bool) (payload row : ℕ→List α)
    (ok:∀i<n,f i=true→payload i=row (CompactRank.count f i)):
    batchRows n f payload=(List.range (CompactRank.count f n)).flatMap row:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have step:=ih (fun i hi=>ok i (by omega))
    rw [batchRows,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    change batchRows n f payload++_=_
    rw [step,CompactRank.count]
    cases h:f n with
    | false=>simp only [Bool.false_eq_true,if_false,Bool.toNat_false,Nat.add_zero,List.append_nil]
    | true=>simp only [if_true,ok n (by omega) h,Bool.toNat_true,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem paired_rows (n : ℕ) (bytes : ℕ→List α):
    (List.range n).flatMap (fun i=>bytes (i*2)++bytes (i*2+1))=(List.range (n*2)).flatMap bytes:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih,Nat.succ_mul]
    rw [show n*2+2=(n*2+1)+1 from rfl,List.range_succ,List.range_succ,List.flatMap_append,List.flatMap_append]
    simp only [List.flatMap_singleton,List.append_assoc]

theorem join_rows (a b : ℕ) (bytes : ℕ→List α):
    (List.range a).flatMap (fun i=>bytes (i*2)++bytes (i*2+1))++
    (List.range b).flatMap (fun i=>bytes ((a+i)*2)++bytes ((a+i)*2+1))=
    (List.range ((a+b)*2)).flatMap bytes:=by
  rw [←paired_rows,List.range_add,List.flatMap_append,List.flatMap_map]

theorem series (O : Owners w g b) (p : Program (Gate (Fin w)) g) (Y X : Fin (wires O p*2)→Bool)
    (sp ln : ℕ→List Bool)
    (s:∀i<(w+g)*b,flag O p i=true→let n:=CompactRank.count (flag O p) i
      sp i=NativePhysicalSlots.File.edgeRow (NativeGraphTrial.endpoints (leftId O p) (rightId O p)) Y X (n*2)++
        NativePhysicalSlots.File.edgeRow (NativeGraphTrial.endpoints (leftId O p) (rightId O p)) Y X (n*2+1))
    (l:∀i<(w+g)*b,linkFlag O p i=true→let n:=total O p+CompactRank.count (linkFlag O p) i
      ln i=NativePhysicalSlots.File.edgeRow (NativeGraphTrial.endpoints (leftId O p) (rightId O p)) Y X (n*2)++
        NativePhysicalSlots.File.edgeRow (NativeGraphTrial.endpoints (leftId O p) (rightId O p)) Y X (n*2+1)):
    batchRows ((w+g)*b) (flag O p) sp++batchRows ((w+g)*b) (linkFlag O p) ln=Source.file O p Y X:=by
  let row:=NativePhysicalSlots.File.edgeRow (NativeGraphTrial.endpoints (leftId O p) (rightId O p)) Y X
  rw [by_rank _ _ sp (fun i=>row (i*2)++row (i*2+1)) s,by_rank _ _ ln (fun i=>row ((total O p+i)*2)++row ((total O p+i)*2+1)) l]
  exact join_rows (total O p) (linkCount O p) row

end Paper7.CircuitBlocks.Boundary.Emit
#print axioms Paper7.CircuitBlocks.Boundary.Emit.series

