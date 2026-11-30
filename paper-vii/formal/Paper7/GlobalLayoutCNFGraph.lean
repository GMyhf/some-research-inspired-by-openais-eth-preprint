import Paper7.GlobalLayoutCNFPorts
import Paper7.NativeDfsRootFrame
import Paper7.AlgebraSourceCNFGraph
import Paper7.NativeValueProbeSlots

/-! The graph that enters the deterministic packing code is written from
the compact formula. Every ordered literal gets a variable half-edge and
a clause half-edge sharing one actual degree-two subdivision column. -/
noncomputable section
namespace Paper7.GlobalLayout.CNFGraph
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NativePublicNumbers NativeDfsNetwork
open NativeGraphTrial NativePhysicalSlots NativePhysicalSlots.File NativeBinary CircuitEncoding.Code
open CNFPorts CNFCloning PermissionDiagonalOrder SourceFormula NativeDfsActive NativeMoment
attribute [local irreducible] Computes Prints

abbrev Nm (p:Form):=Fin (p.val.n+p.val.m)
abbrev Col (p:Form):=Fin (total p.val.F)
abbrev E (p:Form):=Position p.val.F×Bool
def rowId (p:Form) (v:Nodes p.val.F):Nm p:=finSumFinEquiv v
def column (p:Form) (e:E p):Col p:=numbering p.val.F e.1
def vertex (p:Form) (e:E p):Nm p:=rowId p (sideOwner p.val.F e)
def occurrences (p:Form):List (E p):=(List.finRange p.val.m).flatMap (fun c=>
  (List.finRange (p.val.F[c].length)).flatMap (fun j=>[(⟨c,j⟩,false),(⟨c,j⟩,true)]))
def all_ (p:Form):ℕ:=(occurrences p).length
def edge (p:Form) (i:Fin (all_ p)):E p:=(occurrences p).get i
def graph (p:Form) (s d w:ℕ) (desc:Files.Word):OriginalGraph where
  E:=all_ p
  V:=p.val.n+p.val.m
  H:=total p.val.F
  x:=vertex p∘edge p
  y:=column p∘edge p
  Y:=fun _=>false
  X:=fun _=>false
  s:=s
  delta:=d
  p:=w
  ell:=1
  descriptor:=desc

def physical (p:Form) (e:E p):Files.Word:=field (p.val.n+p.val.m).size (vertex p e).val++
    (field (total p.val.F).size (column p e).val++[false,false])

theorem size_from {A:Type} (src:A→Files.Word) (n:A→ℕ) (num:Prints src (fun a=>tally (n a))):
    Prints src (fun a=>tally (n a).size):=by
  apply (logarithm_from src (fun a=>n a+1) (fun _=>Nat.succ_pos _) num.successor).congr
  intro a;exact congrArg tally (ProbeSlots.size_eq _).symm

theorem vertices:Prints source (fun p=>tally (p.val.n+p.val.m)):=names.tallyAdd (CNFPad.count_file.reindex Subtype.val)

theorem rightPort:Prints litFile (fun i=>field (total i.1.1.val.F).size (rank_ i)):=by
  have size_:=size_from _ _ count
  exact binaryId _ _ _ ((copy litFile).first.first.then_ (size_.reindex (fun i:Lit=>i.1.1))) occurrence
    (fun i=>(numbering _ (pos i)).isLt.trans (Nat.size_le.mp le_rfl))

theorem leftPort (side:Bool):Prints litFile (fun i=>field (i.1.1.val.n+i.1.1.val.m).size (vertex i.1.1 (pos i,side)).val):=by
  have size_:=size_from _ _ vertices
  have w:Prints litFile (fun i=>tally (i.1.1.val.n+i.1.1.val.m).size):=
    (copy litFile).first.first.then_ (size_.reindex (fun i:Lit=>i.1.1))
  apply binaryId _ _ _ w _ (fun i=>(vertex i.1.1 (pos i,side)).isLt.trans (Nat.size_le.mp le_rfl))
  cases side with
  | false=>exact owner
  | true=>exact ((copy litFile).first.first.then_ (names.reindex (fun i:Lit=>i.1.1))).tallyAdd (copy litFile).first.second

theorem pairPorts:Prints litFile (fun i=>physical i.1.1 (pos i,false)++physical i.1.1 (pos i,true)):=by
  have tail_:=rightPort.append (constant litFile [false,false])
  exact ((leftPort false).append tail_).append ((leftPort true).append tail_)

theorem records:Prints source (fun p=>(occurrences p).flatMap (physical p)):=by
  let one (r:Row) (j:Fin (row r).length):=(physical r.1 (pos ⟨r,j⟩,false)++physical r.1 (pos ⟨r,j⟩,true))
  have rows:=ChoiceGrid.collect rowFile (fun r=>(row r).length) one (CNFPad.arity_file.reindex row) pairPorts
  have allR:=ChoiceGrid.collect source (fun p:Form=>p.val.m) (fun p j=>(List.finRange (row ⟨p,j⟩).length).flatMap (one ⟨p,j⟩))
      (CNFPad.count_file.reindex Subtype.val) rows
  apply allR.congr;intro p;simp only [occurrences,List.flatMap_assoc,List.flatMap_cons,List.flatMap_nil,List.append_nil];rfl

theorem actual (p:Form) (s d w:ℕ) (desc:Files.Word):
    (graph p s d w desc).graph.raw=(occurrences p).flatMap (physical p):=by
  let g:=graph p s d w desc
  change blocks (all_ p) (edgeRow (endpoints g.x g.y) g.Y g.X)=_
  unfold blocks
  rw [←List.map_coe_finRange,List.flatMap_map]
  have eq:∀j:Fin (all_ p),edgeRow (endpoints g.x g.y) g.Y g.X j.val=physical p (edge p j):=by
    intro j;have hj:j.val<g.E:=j.isLt
    unfold edgeRow edgeIndex bitAt;simp only [dif_pos hj,Bool.false_eq_true,if_false,if_true];rfl
  rw [show (fun j:Fin (all_ p)=>edgeRow (endpoints g.x g.y) g.Y g.X j.val)=physical p∘edge p from funext eq]
  exact CNFPad.from_list (occurrences p) (physical p)

end Paper7.GlobalLayout.CNFGraph
#print axioms Paper7.GlobalLayout.CNFGraph.records
#print axioms Paper7.GlobalLayout.CNFGraph.actual
