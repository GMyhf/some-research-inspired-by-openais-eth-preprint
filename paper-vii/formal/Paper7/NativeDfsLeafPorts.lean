import Paper7.NativeDfsPortWords
import Paper7.NativeGraphOriginalSource
import Paper7.NativePhysicalStreamBytes

/-! At a leaf the current assignment is an actual E-bit bank. Edges
are scanned in original order and only those with the requested
physical endpoint are emitted, including parallel edges separately. -/
noncomputable section
namespace Paper7.NativeDfsLeaf
open NativeDfsNetwork.PortWords NativePhysicalSlots NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphTrial
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation

def spinsAt (n vw cw:Term k):Term k:=n.times ((vw.plus cw).plus (.constant 2))
def collect (side:Bool) (b u src spin n vw cw owner:Term k):Plan k:=
  maskedLoop n (readsID side b.up u.up src.up vw.up cw.up index owner.up) (put (.read (spin.up.plus index)))

def filter_ (side:Bool) (x:Fin E→Fin V) (y:Fin E→Fin B) (q:ℕ) (i:Fin E):Bool:=
  decide (q=(if side then (y i).val else (x i).val))
def selected (side:Bool) (x:Fin E→Fin V) (y:Fin E→Fin B) (q:ℕ) (σ:Fin E→Bool):List Bool:=
  (slots (filter_ side x y q)).map σ

theorem left_ports (x:Fin E→Fin V) (y:Fin E→Fin B) (q:Fin V) (σ:Fin E→Bool):
    selected false x y q.val σ=NativeDfsNetwork.PortWords.word x q σ:=by
  apply congrArg (fun f=>List.map σ (slots f));funext i
  simp [filter_,incidents,Fin.ext_iff,eq_comm]
theorem right_ports (x:Fin E→Fin V) (y:Fin E→Fin B) (q:Fin B) (σ:Fin E→Bool):
    selected true x y q.val σ=NativeDfsNetwork.PortWords.word y q σ:=by
  apply congrArg (fun f=>List.map σ (slots f));funext i
  simp [filter_,incidents,Fin.ext_iff,eq_comm]

theorem collected (side:Bool) (b u src spin n vw cw owner:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X σ:Fin E→Bool)
    (grid:Powers m (b.eval v) (u.eval v) C) (w:vw.eval v=V.size ∧ cw.eval v=B.size)
    (nodes:owner.eval v<(if side then B else V)) (edges:n.eval v=E)
    (budget:max (max V B) (max V.size B.size)≤u.eval v) (fee:E≤u.eval v)
    (fit:src.eval v+(rawEdges x y Y X).length≤C) (wires:view m (src.eval v) (rawEdges x y Y X).length=rawEdges x y Y X)
    (limit:spin.eval v+E≤C) (data:∀i:Fin E,m (spin.eval v+i.val:ℕ)=σ i):
    text_ (u.eval v) m C (collect side b u src spin n vw cw owner) v=selected side x y (owner.eval v) σ:=by
  classical
  let f:=filter_ side x y (owner.eval v)
  have own_ (i:Fin E):(readsID side b.up u.up src.up vw.up cw.up index owner.up).holds (extend v i.val) m C↔f i=true:=by
    let z:=extend v i.val
    have input:=bare_id side b.up u.up src.up vw.up cw.up index owner.up z m C x y Y X i
      (by simpa only [Term.lifted,z] using grid) (by simpa only [Term.lifted,z] using w)
      (index_value ..) (by simpa only [Term.lifted,z] using nodes) (by simpa only [Term.lifted,z] using budget)
      (by simpa only [Term.lifted,z] using fit) (by simpa only [Term.lifted,z] using wires)
    rw [input];simp only [Term.lifted,z,f,filter_,decide_eq_true_eq];cases side <;>simp [original_id]
  have one_ (i:Fin E) (_yes:f i=true):text_ (u.eval v) m C (put (.read (spin.up.plus index))) (extend v i.val)=[σ i]:=by
    rw [Stream.one_];congr 1;apply determined
    have addr:(spin.up.plus index).eval (extend v i.val)=spin.eval v+i.val:=by
      change spin.up.eval (extend v i.val)+index.eval (extend v i.val)=_;rw [Term.lifted,index_value]
    change (_<C ∧ m ((spin.up.plus index).eval (extend v i.val))=true)↔_
    rw [addr,data i,and_iff_right (by have:=i.isLt;omega)]
  rw [collect,masked_ _ _ _ _ _ _ _ edges fee f (fun i=>[σ i]) own_ one_,←List.map_eq_flatMap];rfl
end Paper7.NativeDfsLeaf
#print axioms Paper7.NativeDfsLeaf.collected
