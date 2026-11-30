import Paper7.CircuitLanguageExactWidthSharpCount
import Paper7.CircuitLanguageExactWidthCNFShapes

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.Shift
open Relativized Counter CircuitEncoding GateCNF

def inner (u n : ℕ) (a : Word):=Tagged.pairWord (Fields.natField n) (Fields.unary u++a)
def packet (w u n : ℕ) (a b : Word):=Tagged.pairWord (inner u n a) (Fields.unary w++b)
def payload (w u n : ℕ):=List.replicate (u+1-Fields.width n) false++Code.field (Fields.width n) n++List.replicate (w-u) false

theorem restored (w u n : ℕ) (le:u≤w) (cap:n≤2^u):
    payload w u n=Code.field (w+1) (n*2^(w-u)):=by
  have B:=digit_bound n u cap;have bit:=Fields.width_pos n
  let xs:=payload w u n
  have size_:xs.length=w+1:=by simp only [xs,payload,List.length_append,List.length_replicate,Code.field_length];omega
  have value:amount xs=n*2^(w-u):=by
    simp only [xs,payload,append_amount,zero_value,amount_field _ _ bit,zero_mul,zero_add,List.length_replicate,add_zero]
  have canon:=canonical_field xs;rw [size_,value] at canon;exact canon.symm

def leftPos (a : ℕ):=a+1
def rightPos (a : ℕ):=a+1+a
def numberPos (a b : ℕ):=leftPos a+leftPos b
def smallPos (a b : ℕ):=leftPos a+rightPos b
def bitsPos (a b B : ℕ):=numberPos a b+leftPos B

theorem part_pair (h:Segment xs s (Tagged.pairWord a b)):
    Segment xs s (Fields.unary a.length) ∧ Segment xs (s+leftPos a.length) a ∧ Segment xs (s+rightPos a.length) b:=by
  have fst:=segment_left h;have tail_:=segment_right h;have box:=segment_left tail_;have right:=segment_right tail_
  have len:(Fields.unary a.length).length=a.length+1:=by simp [Fields.unary]
  rw [len] at box right
  exact ⟨fst,box,by simpa only [rightPos,Nat.add_assoc] using right⟩

theorem locations (w u n : ℕ) (a b : Word):
    let x:=packet w u n a b;let A:=(inner u n a).length;let B:=(Fields.natField n).length;let D:=Fields.width n
    Segment x 0 (Fields.unary A) ∧ Segment x (leftPos A) (Fields.unary B) ∧
    Segment x (rightPos A) (Fields.unary w) ∧ Segment x (smallPos A B) (Fields.unary u) ∧
    Segment x (numberPos A B) (Fields.unary D) ∧ Segment x (bitsPos A B D) (Code.field D n):=by
  let x:=packet w u n a b;let A:=(inner u n a).length;let B:=(Fields.natField n).length
  have outer:=part_pair (a:=inner u n a) (b:=Fields.unary w++b) (segment_self x)
  simp only [Nat.zero_add] at outer
  have middle_:=part_pair (a:=Fields.natField n) (b:=Fields.unary u++a) outer.2.1
  have field_:=segment_right (ys:=Fields.unary (Fields.width n)) (zs:=Code.field (Fields.width n) n) middle_.2.1
  rw [show (Fields.unary (Fields.width n)).length=leftPos (Fields.width n) by simp [Fields.unary,leftPos]] at field_
  exact ⟨outer.1,middle_.1,segment_left outer.2.2,segment_left middle_.2.2,segment_left middle_.2.1,field_⟩

theorem header_bound (h:Segment xs a (Fields.unary n)):n≤xs.length:=by
  have bound:=segment_bound h
  simp only [Fields.unary,List.length_append,List.length_replicate,List.length_singleton] at bound;omega

end Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.Shift
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.Shift.locations
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.Shift.restored

