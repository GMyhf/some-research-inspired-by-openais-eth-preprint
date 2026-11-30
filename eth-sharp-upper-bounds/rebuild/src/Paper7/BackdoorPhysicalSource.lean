import Paper7.BackdoorPhysicalSearchExecution
import Paper7.NativeDfsReplayFile

namespace Paper7.QuadraticVerifier.BackdoorCount.Explicit.Original
open Scan Search CircuitBlocks.Boundary CircuitBlocks.Boundary.Source CircuitBlocks.Boundary.BlockEntry
open NativeBinary CircuitLanguages CircuitLanguages.Preparation
open CountCompiler.GateCNF WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter

def matrix (s n:ℕ) (bit:ℕ→ℕ→Bool):List Bool:=(List.range s).flatMap (fun i=>List.ofFn (fun j:Fin n=>bit i j.val))
theorem matrix_length (s n:ℕ) (bit:ℕ→ℕ→Bool):(matrix s n bit).length=s*n:=by
  induction s with
  | zero=>simp [matrix]
  | succ s ih=>simp only [matrix,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,List.length_ofFn] at *;rw [ih,Nat.succ_mul]

theorem board (xs:List Bool) (pos s n:ℕ) (f:ℕ→ℕ→Bool) (source:Segment xs pos (matrix s n f)):
    Board (memory xs) pos s n f:=by
  intro i hi j hj;let row:=fun a:ℕ=>List.ofFn (fun t:Fin n=>f a t.val)
  have seg:=segment_flat (List.range s) row n (fun a _=>List.length_ofFn) i (by simpa using hi)
  have inside:=(segment_shift source seg)
  have posi:i<(List.range s).length:=by simpa using hi
  have length_:j<(row ((List.range s)[i]'posi)).length:=by simpa only [row,List.length_ofFn] using hj
  simpa only [List.getElem_range,row,List.getElem_ofFn] using segment_bit inside j length_

def owner (L:Input n r) (j i:ℕ):Bool:=((occurrences L)[j]?).any (fun q=>decide (q.1.val=i))
def allowed (A:Support n):List Bool:=List.ofFn (fun j:Fin n=>decide (j∈A))
def payload (L:Input n r) (A:Support n):List Bool:=
  let s:=(occurrences L).length;allowed A++(matrix s r (owner L)++matrix s n (Data.incidence L))
def values (n r s b:ℕ):Fin 4→ℕ:=![n,r,s,b]
def bodySize (N R S:Term k):Term k:=N.plus ((S.times R).plus (S.times N))
def overflow (N R S:Term k):Term k:=(.constant 1:Term k).plus (bodySize N R S)
def layout (N R S b:Term k):Layout k:=
  let one:Term k:=.constant 1;let tags:=one.plus N;let table_:=tags.plus (S.times R)
  let p:=overflow N R S;let first:=p.plus one;let second:=first.plus b;let cursor:=second.plus b
  ⟨N,S,b,table_,one,first,second,cursor,(cursor.plus one).plus N⟩
def srcLayout:=layout (.var 0:Term 4) (.var 1) (.var 2) (.var 3)
def srcOverflow:=overflow (.var 0:Term 4) (.var 1) (.var 2)
def lengthT:=bodySize (.var 0:Term 4) (.var 1) (.var 2)
def width:Term 4:=(.var 0:Term 4).plus (.constant 1)

theorem payload_length (L:Input n r) (A:Support n):
    (payload L A).length=n+((occurrences L).length*r+(occurrences L).length*n):=by simp only [payload,List.length_append,allowed,List.length_ofFn,matrix_length]

theorem zero_digit (b i:ℕ):Trits.digit (Trits.word b 0) i=0:=by
  induction b generalizing i with
  | zero=>cases i <;>rfl
  | succ b ih=>cases i with
    | zero=>rfl
    | succ j=>exact ih j

theorem length_value (n r s b:ℕ):lengthT.eval (values n r s b)=n+(s*r+s*n):=by
  change n+(((.var 2:Term 4).times (.var 1)).eval _+((.var 2:Term 4).times (.var 0)).eval _)=_
  rw [Term.times_value,Term.times_value];rfl

theorem file_bank (L:Input n r) (A:Support n) (b:ℕ):
    let s:=(occurrences L).length;let v:=values n r s b;let xs:=payload L A;let m:=memory (false::xs)
    Bank srcLayout srcOverflow v L (Trits.word b 0) ∧ DataBits srcLayout v m L A (Trits.word b 0) ∧ m 0=false:=by
  let s:=(occurrences L).length;let v:=values n r s b;let xs:=payload L A;let m:=memory (false::xs)
  let ids:=matrix s r (owner L);let incs:=matrix s n (Data.incidence L);let raw:=false::xs
  let p:=1+(n+(s*r+s*n));let t:=1+n+s*r
  have l0:(allowed A).length=n:=List.length_ofFn
  have lid:ids.length=s*r:=matrix_length ..
  have rawLen:raw.length=p:=by change (payload L A).length+1=p;rw [payload_length];unfold p s;omega
  have pa:srcOverflow.eval v=p:=congrArg (1+·) (length_value n r s b)
  have ta:srcLayout.table_.eval v=t:=by
    change 1+n+((.var 2:Term 4).times (.var 1)).eval _=_;rw [Term.times_value];rfl
  have aa:srcLayout.allow.eval v=1:=rfl
  have oa:srcLayout.ones.eval v=p+1:=congrArg (·+1) pa
  have wa:srcLayout.twos.eval v=p+1+b:=congrArg (·+b) oa
  have ha:srcLayout.live.eval v=p+1+b+b:=congrArg (·+b) wa
  have ts:t+s*n≤p:=by unfold t p;omega
  have as_:1+n≤p:=by unfold p;omega
  have gt:0<t:=by unfold t;omega
  have gp:0<p:=by unfold p;omega
  have f:Bank srcLayout srcOverflow v L (Trits.word b 0):=by
    have z:=Trits.length_word b 0
    refine ⟨⟨rfl,rfl,z.symm,?_,?_,?_,?_,le_refl _⟩,pa ▸ gp,ta ▸ gt,by rw [aa];decide,?_,?_,?_,?_,?_⟩
    · rw [ta,ha];change t+s*n≤_;omega
    · rw [aa,ha];omega
    · rw [oa,ha,z];omega
    · rw [wa,ha,z]
    · rw [ta,pa];exact ts
    · rw [aa,pa];exact as_
    · rw [oa,pa]
    · rw [wa,pa,z]
    · rw [ha,pa,z]
  have src:Segment raw 1 xs:=⟨[false],[],by simp [raw],rfl⟩
  have perms:Segment raw 1 (allowed A):=segment_left src
  have tail_:Segment raw (1+n) (ids++incs):=l0 ▸ segment_right src
  have mats:Segment raw t incs:=by
    change Segment raw (1+n+s*r) incs;rw [←lid];exact segment_right tail_
  have blank (i:ℕ) (lo:p ≤ i):m i=false:=by
    apply memory_blank raw i;right;exact_mod_cast rawLen.symm ▸ lo
  refine ⟨f,⟨?_,?_,?_,?_⟩,memory_at raw ⟨0,by change 0<xs.length+1;omega⟩⟩
  · rw [ta];exact board raw t s n (Data.incidence L) mats
  · intro i hi;have get_:=segment_bit perms i (hi.trans_eq l0.symm)
    simpa only [allowed,List.getElem_ofFn,memAt,dif_pos hi] using get_
  · intro i _;rw [oa];change m (p+1+i:ℕ)=flagAt (Trits.word b 0) 1 i
    rw [blank _ (by omega),flagAt,zero_digit];decide
  · intro i _;rw [wa];change m (p+1+b+i:ℕ)=flagAt (Trits.word b 0) 2 i
    rw [blank _ (by omega),flagAt,zero_digit];decide

end Paper7.QuadraticVerifier.BackdoorCount.Explicit.Original
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Original.file_bank
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Original.board
