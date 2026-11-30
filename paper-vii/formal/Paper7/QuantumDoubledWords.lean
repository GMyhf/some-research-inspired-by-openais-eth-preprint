import Paper7.QuantumDoubledNative
import Paper7.QuantumPolynomialKernel

/-! All tables of the actual doubled graph are integral cyclotomic
words, including the sum of the two unobserved quiet-line squares.
The stored conjugate is the exact negacyclic coordinate involution. -/
noncomputable section
namespace Paper7.QuantumDoubled
open QuantumCyclotomic QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumTerminal QuantumMarginal
open scoped Classical BigOperators
def oriented (b:Bool) (q:Word):Word:=if b then conj q else q
theorem oriented_ (b:Bool) (q:Word):value (oriented b q)=orient b (value q):=by cases b <;>simp [oriented,orient]
def squared (q:Word):Word:=mul q (conj q)
def endWord (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (i:Fin n) (side:Bool) (s:Edge gs J→Bool):Word:=
  if h:i∈free gs J then oriented side (wire gs x (extend (oldBits side s)) i (finalBit s side ⟨i,h⟩))
  else if i∈J then oriented side (wire gs x (extend (oldBits side s)) i (z i))
  else if side then one else
    let T:=(prepared gs x).2.mat i
    add (squared (T false (x i))) (squared (T true (x i)))
def leftWord (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (t:Vertex gs x z J) (s:Edge gs J→Bool):Word:=match t with
  | .inl (i,b)=>oriented b (halfValue true (list_ gs x z)[i.val] (extend (oldBits b s)))
  | .inr i=>if finalBit s false i=finalBit s true i then one else zero
def rightWord (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (t:Segment gs x z) (s:Edge gs J→Bool):Word:=
  match split_ gs x z t.1 with
  | .inl j=>oriented t.2 (halfValue false (prepared gs x).1[j.val] (extend (oldBits t.2 s)))
  | .inr i=>endWord gs x z J i t.2 s
theorem endWord_value (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (i:Fin n) (side:Bool) (s:Edge gs J→Bool):
    value (endWord gs x z J i side s)=endValue gs x z J i side s:=by
  unfold endWord endValue;split
  · exact oriented_ .. 
  · split
    · exact oriented_ ..
    · cases side <;>simp [squared,add_comm]
theorem leftWord_value (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (t:Vertex gs x z J) (s:Edge gs J→Bool):
    value (leftWord gs x z J t s)=lvalue gs x z J t s:=by
  cases t with
  | inl i=>exact oriented_ ..
  | inr i=>by_cases e:finalBit s false i=finalBit s true i <;>simp [leftWord,lvalue,equality,e]
theorem rightWord_value (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (t:Segment gs x z) (s:Edge gs J→Bool):
    value (rightWord gs x z J t s)=rvalue gs x z J t s:=by
  cases eq:split_ gs x z t.1 <;>simp only [rightWord,rvalue,eq,oriented_,endWord_value]
#print axioms rightWord_value
end Paper7.QuantumDoubled
end
