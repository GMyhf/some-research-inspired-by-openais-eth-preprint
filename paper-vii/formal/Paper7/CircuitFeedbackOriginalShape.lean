import Paper7.CircuitFeedbackRound
import Paper7.CircuitBlocksBoundaryRawTopology

namespace Paper7.CircuitBlocks.Feedback.Search
open SharedCircuit TruthCNF CircuitEncoding Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

def source (p:Graph w g) (o:Fin g):List Bool:=Code.write (circuit p o)
def values (n w g bits limit height:ℕ):Fin 6→ℕ:=![n,w,g,bits,limit,height]
def headerAt (bits:Term k):=(((bits.plus bits).plus bits).plus (.constant 2))
def original:Layout 6:=
  let N:Term 6:=.var 0;let W:Term 6:=.var 1;let G:Term 6:=.var 2;let B:Term 6:=.var 3
  let U:=W.plus G;let found:=plus1 N
  ⟨found.plus U,W,G,B,headerAt B,found,.var 4,.var 5,(plus1 found).plus U⟩

theorem shape (p:Graph w g) (o:Fin g) (limit height:ℕ):
    let xs:=source p o;let v:=values xs.length w g (Code.width w g) limit height;let m:=memory (false::xs)
    Valid original v w g ∧ Body original v p m ∧ Holds original v m (List.replicate (w+g) false) ∧ m 0=false:=by
  let xs:=source p o;let n:=xs.length;let B:=Code.width w g;let v:=values n w g B limit height;let m:=memory (false::xs)
  let hdr:=List.replicate B true++[false]++Code.field B w++Code.field B g
  have hlen:hdr.length=3*B+1:=by simp [hdr,Code.field_length];omega
  have spell:xs=hdr++(Code.block B (table p (fun _=>none))++Code.field B (w+o.val)):=by
    simp only [xs,source,circuit,Code.write,Code.address,hdr,List.append_assoc];rfl
  have blocklen:3*B+1+g*(6+2*B)≤n:=by
    have eq:n=g*(6+2*B)+4*B+1:=Code.size (circuit p o)
    omega
  have start:original.start.eval v=3*B+2:=by change B+B+B+2=_;omega
  have found:original.found.eval v=n+1:=rfl
  have total:original.N.eval v=n+1+(w+g):=rfl
  have work:original.work.eval v=n+1+1+(w+g):=rfl
  have cap:=Code.room w g
  refine ⟨⟨rfl,rfl,by change w+g≤2^B;change w+g+2<2^B at cap;omega,by rw [total];omega,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · rw [start,total];change 3*B+2+g*(6+2*B)≤n+1+(w+g);omega
  · rw [total,work];omega
  · rw [found,work]
  · rw [start,found];change 3*B+2+g*(6+2*B)≤n+1;omega
  · rw [start];omega
  · change view m (original.start.eval v) (g*(6+2*B))=Code.block B (table p (fun _=>none))
    let tab:=Code.block B (table p (fun _=>none));let tail_:=Code.field B (w+o.val)
    have all_:view m 0 (false::xs).length=false::xs:=memory_view _
    have whole:false::xs=(false::hdr)++(tab++tail_):=congrArg (false::·) spell
    rw [whole] at all_
    obtain ⟨_,body⟩:=view_split m 0 (false::hdr) _ all_
    rw [Nat.zero_add,List.length_cons,hlen] at body
    obtain ⟨field,_⟩:=view_split m (3*B+1+1) tab tail_ body
    rw [start];change view m (3*B+2) (g*(6+2*B))=tab
    simpa only [tab,Code.block_length] using field
  · intro i hi;rw [found]
    have raw:m (n+1+1+i:ℕ)=false:=memory_blank _ _ (Or.inr (by simp only [List.length_cons];change (n+1:ℤ)≤_;omega))
    refine raw.trans ?_
    have ix:i<w+g:=by simpa only [List.length_replicate] using hi
    simp [Successor.bit,ix]
  · have hit:=memory_at (false::xs) ⟨0,Nat.zero_lt_succ _⟩;exact hit

theorem view_line (m:ℤ→Bool) (a:ℕ) (xs:List Bool) (h:Line m a xs.length (Successor.bit xs)):view m a xs.length=xs:=by
  have same:(fun i:Fin xs.length=>m (a+i.val:ℕ))=xs.get:=by
    funext i;have eq:=h i.val i.isLt
    simpa only [Successor.bit,List.getElem?_eq_getElem i.isLt,Option.getD_some,List.get_eq_getElem] using eq
  rw [view_ofFn,same,List.ofFn_get]

end Paper7.CircuitBlocks.Feedback.Search
#print axioms Paper7.CircuitBlocks.Feedback.Search.shape
#print axioms Paper7.CircuitBlocks.Feedback.Search.view_line

