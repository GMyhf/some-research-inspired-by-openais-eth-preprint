import Paper7.BackdoorPhysicalLeafMatrix
import Paper7.NativeGraphRawFrame
import Paper7.NativePhysicalStreamFile

namespace Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Original
open Explicit Explicit.Scan CircuitBlocks.Boundary CircuitBlocks.Boundary.BlockEntry CircuitBlocks.Boundary.Source
open NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open CountCompiler.GateCNF WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter

def contents (L:BackdoorCount.Input n r) (B z:Support n):List Bool:=
  let s:=(occurrences L).length
  Explicit.Original.allowed B++(Explicit.Original.allowed z++(Explicit.Original.matrix s r (Explicit.Original.owner L)++Explicit.Original.matrix s n (Data.incidence L)))
def loc (N R S:Term k):Pins.Layout k:=
  let own:=N.plus N;let terms:=own.plus (S.times R);let raw:=terms.plus (S.times N);let bk:=raw.plus N
  ⟨N,R,S,terms,own,.constant 0,N,bk⟩
def rawSize (N R S:Term k):Term k:=((N.plus N).plus (S.times R)).plus (S.times N)
def dest (N R S:Term k):Term k:=endRank (loc N R S).book N

theorem word_length (L:BackdoorCount.Input n r) (B z:Support n):
    (contents L B z).length=n+n+(occurrences L).length*r+(occurrences L).length*n:=by
  simp only [contents,List.length_append,Explicit.Original.allowed,List.length_ofFn,Explicit.Original.matrix_length];omega

theorem flag (S:Support n) (xs:List Bool) (a:ℕ) (g:Segment xs a (Explicit.Original.allowed S)):
    Line (memory xs) a n (memAt S):=by
  intro i hi
  have v:=segment_bit g i (by change i<(List.ofFn (fun j:Fin n=>decide (j∈S))).length;simpa only [List.length_ofFn] using hi)
  simpa only [Explicit.Original.allowed,List.getElem_ofFn,memAt,dif_pos hi] using v

theorem bits (L:BackdoorCount.Input n r) (B z:Support n):
    let xs:=contents L B z;let m:=memory xs;let s:=(occurrences L).length
    Line m 0 n (memAt B) ∧ Line m n n (memAt z) ∧ Board m (n+n) s r (Explicit.Original.owner L) ∧
      Board m (n+n+s*r) s n (Data.incidence L):=by
  let xs:=contents L B z;let s:=(occurrences L).length;let one:=Explicit.Original.allowed B;let two:=Explicit.Original.allowed z
  let owners:=Explicit.Original.matrix s r (Explicit.Original.owner L);let terms:=Explicit.Original.matrix s n (Data.incidence L)
  have g:Segment xs 0 (one++(two++(owners++terms))):=segment_self xs
  have a:one.length=n:=List.length_ofFn;have b:two.length=n:=List.length_ofFn;have o:owners.length=s*r:=Explicit.Original.matrix_length ..
  have rest:=segment_right g;rw [a,Nat.zero_add] at rest
  have tail_:=segment_right rest;rw [b] at tail_
  have last:=segment_right tail_;rw [o] at last
  exact ⟨flag B xs 0 (segment_left g),flag z xs n (segment_left rest),Explicit.Original.board xs (n+n) s r _ (segment_left tail_),Explicit.Original.board xs _ s n _ last⟩

def flip (N at_:Term k):Family k:=
  let src:=DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.last k
  .each N (gateTemplate src src (Pins.atOffset at_) (fun b _=>!b))

theorem flipped (N a:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (f:ℕ→Bool) (fit:N.eval v≤a.eval v)
    (src:Line m 0 (N.eval v) f):
    let out:=rows 0 m ((flip N a).rows v)
    Line out (a.eval v) (N.eval v) (fun i=>!f i) ∧ agree (a.eval v) out m:=by
  apply Pins.each_bits N a _ v m (N.eval v) _ fit
  intro i hi y prev
  let j:=DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.last k
  have put:=ResidueVerdict.singleton j j (Pins.atOffset a) (fun b _=>!b) (extend v i) y
  have pos:j.eval (extend v i)=i:=DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.last_value ..
  have result_:y i=f i:=(prev i hi).trans (by simpa only [Nat.zero_add] using src i hi)
  exact ⟨put.1.trans (by rw [pos,result_]),put.2⟩

end Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Original
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Original.bits
#print axioms Paper7.QuadraticVerifier.BackdoorCount.LeafSource.Original.flipped

