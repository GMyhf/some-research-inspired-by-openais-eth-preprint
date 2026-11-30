import Paper7.QuantumChronologicalTensors
import Paper7.QuantumSourceIncidences

/-! Locate the two segment destinations and all four actual gate
sources directly in the original chronological tensor list. A wire
leaving the gate runs only to the next touching two-wire instruction
or to its own terminal segment. -/
noncomputable section
namespace Paper7.QuantumEndpointFile
open QuantumGates QuantumCyclotomic QuantumSegments QuantumFrontier QuantumCircuit QuantumNetwork
def name (s:Bool) (i j:Fin n):Fin n:=if s then j else i
def port_(r:ℕ) (s:Bool) (after_:Bool):=4*r+2*after_.toNat+s.toNat
def slot (r:ℕ) (s:Bool):=3*r+s.toNat
def record (u v:List (Gate n)) (i j:Fin n) (h:i≠j) (g:Double):=u++Gate.double i j h g::v
def item (gs:List (Gate n)) (x z:Basis n) (a:ℕ) (T:Tensor):Prop:=(list_ gs x z)[a]?=some T
theorem slice (p q r:List A) (j:Fin q.length):(p++q++r)[p.length+j.val]?=some q[j.val]:=by
  rw [List.append_assoc,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,
    List.getElem?_append_left j.isLt,List.getElem?_eq_getElem j.isLt]
theorem slots_ (u v:List (Gate n)) (x z:Basis n) (i j:Fin n) (h:i≠j) (g:Double):
    let gs:=record u v i j h g;let r:=stages u;let F:=(prepared u x).2
    item gs x z (3*r+2) (.gate r g) ∧ ∀s:Bool,item gs x z (slot r s)
      (.segment (F.start (name s i j)) (.port (port_ r s false)) (F.mat (name s i j))):=by
  obtain ⟨tail,form,len⟩:=middle_slots u v x z i j h g
  let F:=(prepared u x).2;let r:=stages u;let a:=(prepared u x).1
  let t:List Tensor:=[.segment (F.start i) (.port (leftIn r)) (F.mat i),.segment (F.start j) (.port (rightIn r)) (F.mat j),.gate r g]
  have get (k:Fin 3):item (record u v i j h g) x z (3*r+k.val) t[k.val]:=by
    change (compile (u++Gate.double i j h g::v) 0 _ z)[3*stages u+k.val]?=some _;rw [form,←len];exact slice a t tail k
  refine ⟨get 2,?_⟩;intro s;cases s with | false=>exact get 0 | true=>exact get 1
theorem terminal (gs:List (Gate n)) (x z:Basis n) (u:Fin n):
    item gs x z (3*stages gs+u.val) (.segment ((prepared gs x).2.start u) (.boundary (z u)) ((prepared gs x).2.mat u)):=by
  obtain ⟨eq,sz⟩:=terminal_slots gs x z
  unfold item list_;rw [eq,←sz,List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,List.getElem?_ofFn]
  simp [u.isLt]
theorem located_ (gs:List (Gate n)) (x z:Basis n) (left:Bool) (e:Fin (4*stages gs)) (k:ℕ) (T:Tensor) (read:item gs x z k T) (meets:0<half left e.val T):
    (endpoint gs x z left e).val=k:=by
  obtain ⟨h,eq⟩:=List.getElem?_eq_some_iff.mp read
  let j:Fin (list_ gs x z).length:=⟨k,h⟩
  exact congrArg Fin.val ((located gs x z left e j).mpr (by change 0<half left e.val (list_ gs x z)[k];rwa [eq]))
theorem gate (u v:List (Gate n)) (x z:Basis n) (i j:Fin n) (h:i≠j) (g:Double) (s b:Bool):
    let gs:=record u v i j h g;let r:=stages u
    ∀e:Fin (4*stages gs),e.val=port_ r s b→(endpoint gs x z true e).val=3*r+2:=by
  intro gs r e eq;apply located_ _ _ _ _ _ _ _ (slots_ u v x z i j h g).1
  change 0<gateCount e.val (.gate r g);rw [gate_cell,eq,if_pos (by cases s <;>cases b <;>simp [port_] <;>omega)];decide
theorem incoming (u v:List (Gate n)) (x z:Basis n) (i j:Fin n) (h:i≠j) (g:Double) (s:Bool):
    let gs:=record u v i j h g;let r:=stages u
    ∀e:Fin (4*stages gs),e.val=port_ r s false→(endpoint gs x z false e).val=slot r s:=by
  intro gs r e eq;apply located_ _ _ _ _ _ _ _ ((slots_ u v x z i j h g).2 s)
  change 0<hit _ _+hit _ _;rw [eq];change 0<_+(if port_ (stages u) s false=port_ (stages u) s false then 1 else 0);rw [if_pos rfl];omega
theorem hanging (u quiet_:List (Gate n)) (x:Basis n) (i j:Fin n) (h:i≠j) (g:Double) (s:Bool)
    (free_:name s i j∉support quiet_):
    (prepared (record u quiet_ i j h g) x).2.start (name s i j)=.port (port_ (stages u) s true):=by
  unfold prepared record;rw [prepare_append,Nat.zero_add];dsimp only [prepare]
  rw [quiet _ _ _ _ free_];cases s with
  | false=>simp [name,QuantumNetwork.reset,set2,h,port_,leftOut]
  | true=>simp [name,QuantumNetwork.reset,set2,port_,rightOut]
#print axioms incoming
end Paper7.QuantumEndpointFile
end
