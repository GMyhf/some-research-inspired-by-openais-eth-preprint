import Paper7.QuantumTerminalIndex
import Paper7.QuantumNativeDegree

/-! Use the native incidence map on each internal copy and attach
each of the two additional final edges to its own final segment and
the common equality vertex. The following are genuine local tables
on that graph, with locality derived from the source wire names. -/
noncomputable section
namespace Paper7.QuantumDoubled
open QuantumCyclotomic QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumTerminal
open scoped Classical BigOperators
abbrev Row (gs:List (Gate n)) (x z:Basis n):=Fin (list_ gs x z).length
abbrev Vertex (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):=((Row gs x z)×Bool)⊕OpenWire gs J
abbrev Segment (gs:List (Gate n)) (x z:Basis n):=Row gs x z×Bool
def oldEdge (side:Bool) (j:Fin (4*stages gs)):Edge gs J:=if side then .inl (.inr j) else .inl (.inl j)
def oldBits (side:Bool) (s:Edge gs J→Bool):Internal gs:=fun i=>s (oldEdge side i)
def finalBit (s:Edge gs J→Bool) (side:Bool) (i:OpenWire gs J):Bool:=s (.inr (i,side))
def orient (side:Bool) (v:ℂ):ℂ:=if side then star v else v
def left (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):Edge gs J→Vertex gs x z J
  | .inl (.inl j)=>.inl (endpoint gs x z true j,false)
  | .inl (.inr j)=>.inl (endpoint gs x z true j,true)
  | .inr (i,_)=>.inr i
def right (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):Edge gs J→Segment gs x z
  | .inl (.inl j)=>(endpoint gs x z false j,false)
  | .inl (.inr j)=>(endpoint gs x z false j,true)
  | .inr (i,b)=>(index gs x z i.val,b)
theorem old_left (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (b:Bool) (e:Fin (4*stages gs)):
    left gs x z J (oldEdge b e)=.inl (endpoint gs x z true e,b):=by cases b <;>rfl
theorem old_right (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (b:Bool) (e:Fin (4*stages gs)):
    right gs x z J (oldEdge b e)=(endpoint gs x z false e,b):=by cases b <;>rfl
def endValue (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (i:Fin n) (side:Bool) (s:Edge gs J→Bool):ℂ:=
  if h:i∈free gs J then orient side (value (wire gs x (extend (oldBits side s)) i (finalBit s side ⟨i,h⟩)))
  else if i∈J then orient side (value (wire gs x (extend (oldBits side s)) i (z i)))
  else if side then 1 else ∑b:Bool,value ((prepared gs x).2.mat i b (x i))*star (value ((prepared gs x).2.mat i b (x i)))
def lvalue (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (t:Vertex gs x z J) (s:Edge gs J→Bool):ℂ:=match t with
  | .inl (i,b)=>orient b (value (halfValue true (list_ gs x z)[i.val] (extend (oldBits b s))))
  | .inr i=>equality (finalBit s false i) (finalBit s true i)
def rvalue (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (t:Segment gs x z) (s:Edge gs J→Bool):ℂ:=
  match split_ gs x z t.1 with
  | .inl j=>orient t.2 (value (halfValue false (prepared gs x).1[j.val] (extend (oldBits t.2 s))))
  | .inr i=>endValue gs x z J i t.2 s
theorem local_left (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (i:Vertex gs x z J) (a b:Edge gs J→Bool)
    (same:∀e,left gs x z J e=i→a e=b e):lvalue gs x z J i a=lvalue gs x z J i b:=by
  rcases i with ⟨i,s⟩|j
  · apply congrArg (orient s) <| congrArg value <| local_half _ _ _ _ _
    intro e h;apply same;rw [old_left,(located ..).mpr h]
  · exact congrArg₂ equality (same (.inr (j,false)) rfl) (same (.inr (j,true)) rfl)
theorem local_right (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (u:Segment gs x z) (a b:Edge gs J→Bool)
    (same:∀e,right gs x z J e=u→a e=b e):rvalue gs x z J u a=rvalue gs x z J u b:=by
  rcases u with ⟨u,s⟩
  have internal (e:Fin (4*stages gs)) (h:endpoint gs x z false e=u):oldBits s a e=oldBits s b e:=by
    apply same;rw [old_right,h]
  cases splitAt:split_ gs x z u with
  | inl j=>
    simp only [rvalue,splitAt]
    have r:u=earlier gs x z j:=by rw [←QuantumTerminal.first,←splitAt,Equiv.symm_apply_apply]
    subst u
    apply congrArg (orient s) <| congrArg value <| local_half _ _ _ _ _
    intro e hit
    apply internal;apply (located ..).mpr;rw [earlier_tensor];exact hit
  | inr i=>
    simp only [rvalue,splitAt]
    have r:u=index gs x z i:=by rw [←last,←splitAt,Equiv.symm_apply_apply]
    subst u
    have incoming:=is_uniform gs x z i (oldBits s a) (oldBits s b) internal
    unfold endValue;split
    · next act=>
      have chosen:finalBit a s ⟨i,act⟩=finalBit b s ⟨i,act⟩:=same (.inr (⟨i,act⟩,s)) rfl
      dsimp only [wire];rw [incoming,chosen]
    · split
      · dsimp only [wire];rw [incoming]
      · rfl
def net (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):NativeNetwork.Net ℂ where
  E:=Edge gs J
  V:=Vertex gs x z J
  W:=Segment gs x z
  eFinite:=inferInstance
  vFinite:=inferInstance
  wFinite:=inferInstance
  left:=left gs x z J
  right:=right gs x z J
  lval:=lvalue gs x z J
  rval:=rvalue gs x z J
  llocal:=local_left gs x z J
  rlocal:=local_right gs x z J
#print axioms net
end Paper7.QuantumDoubled
end
