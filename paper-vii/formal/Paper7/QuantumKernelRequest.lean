import Paper7.QuantumLocalArchive
import Paper7.QuantumLocalAddressFile
import Paper7.NativeDfsCreationNames

/-! Use exactly the combined source vertex and creation-word field
of D1. The same local decoder accepts the root descriptor followed
by the actual padded address and the incident spin bits. -/
noncomputable section
namespace Paper7.QuantumKernelRequest
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumDoubledNames QuantumRootGeometry QuantumLocalArchive
open NativeDfsControl.Files NativeGraphTrial NativeDfsNetwork.Directory.Creation NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
abbrev Source:=QuantumMeasuredParameters.Input
def edges (double:Bool) (a:Source):ℕ:=if double then span a.gs a.J else base a.gs
def lefts (double:Bool) (a:Source):ℕ:=if double then Lcount a.gs a.x a.z a.J else (list_ a.gs a.x a.z).length
def rights (double:Bool) (a:Source):ℕ:=if double then Rcount a.gs a.x a.z else (list_ a.gs a.x a.z).length
def le (double:Bool) (a:Source):Fin (edges double a)→Fin (lefts double a):=by
  cases double with | false=>exact endpoint a.gs a.x a.z true | true=>exact Lname a.gs a.x a.z a.J
def re (double:Bool) (a:Source):Fin (edges double a)→Fin (rights double a):=by
  cases double with | false=>exact endpoint a.gs a.x a.z false | true=>exact Rname a.gs a.x a.z a.J
def geo (s:Bool) (a:Source):=rawEdges (le s a) (re s a) (fun _=>false) (fun _=>false)
theorem params (s:Bool) (a:Source):((ecount s).eval a.env=edges s a) ∧ ((left s).eval a.env=lefts s a) ∧ ((right s).eval a.env=rights s a):=by
  obtain ⟨a_,b,c,d,e,f⟩:=values_ a;cases s with | false=>exact ⟨a_,c,d⟩ | true=>exact ⟨b,e,f⟩
theorem layout (s:Bool) (a:Source):QuantumRootGeometry.root s a=
    pair (tally (edges s a)) (pair (tally (lefts s a)) (pair (tally (rights s a)) (geo s a))):=by
  obtain ⟨h,l,r⟩:=params s a;rw [QuantumRootGeometry.root,h,l,r];cases s <;>rfl
structure Query (double:Bool) where
  i:Source
  address:Fin (lefts double i+rights double i)
  σ:Fin (edges double i)→Bool
def Query.width (q:Query s):=originWidth (lefts s q.i+rights s q.i) (edges s q.i)
def Query.isLeft (q:Query s):Bool:=decide (q.address.val<lefts s q.i)
def Query.localID (q:Query s) (side:Bool):ℕ:=if side then q.address.val-lefts s q.i else q.address.val
def Query.spins (q:Query s) (side:Bool):List Bool:=selected side (le s q.i) (re s q.i) (q.localID side) q.σ
def Query.source (q:Query s):=pair (archive s q.i) (pair (CircuitEncoding.Code.field q.width q.address.val) (q.spins (!q.isLeft)))
theorem root (s:Bool):Prints (Query.source (s:=s)) (fun q=>pair (tally (edges s q.i)) (pair (tally (lefts s q.i)) (pair (tally (rights s q.i)) (geo s q.i)))):=by
  let from_:=copy (Query.source (s:=s))
  exact from_.first.second.first.congr (fun q=>layout s q.i)
def Query.readAddress (q:Query s):QuantumLocalAddress.Query:=
  ⟨_,q.width,q.address,by
    apply le_trans (b:=q.width) _ (Nat.lt_two_pow_self (n:=q.width)).le
    change lefts s q.i+rights s q.i≤originWidth (lefts s q.i+rights s q.i) (edges s q.i)
    unfold originWidth NativeDfsNetwork.Directory.charge;omega⟩
theorem ordinal (s:Bool):Prints (Query.source (s:=s)) (fun q=>tally q.address.val):=by
  let sizes:=root s;let copy_:=copy (Query.source (s:=s));let tot:=sizes.second.first.tallyAdd sizes.second.second.first
  have code:=copy_.second.first
  exact (tot.both code).then_ (QuantumLocalAddress.ordinary.reindex (Query.readAddress (s:=s)))
theorem direction (s:Bool):Prints (Query.source (s:=s)) (fun q=>[q.isLeft]):=by
  let a:=ordinal s;let b:=(root s).second.first
  exact ((a.both b).then_ (lessThan _ _)).congr (fun q=>by simp only [Query.isLeft,tally,List.length_replicate])
#print axioms ordinal
#print axioms direction
end Paper7.QuantumKernelRequest
end
