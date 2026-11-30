import Paper7.CircuitBlocksLocalReplay
import Paper7.CircuitBlocksBoundaryRawMachine

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF NativeBinary CircuitEncoding CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionExposedPublicPowers
open QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open Emit

def nameAt (W G B:Term k):=afterGrid (ownersAt G B) (unitCount W G) B
def listed (n W G K B J:Term k):Fin 6→Term k:=![n,W,G,K,B,J]
def listing (n W G K B J:Term k):Plan k:=
  NativeGraphFrame.frame (by decide:6≤252) (fun i=>NativeGraphFrame.unary (by decide) i (listed n W G K B J i)) (interval (.constant 0) n)
def readName (n W G K B:Term k):Plan k:=
  bindField (powerBase n) n (nameAt W G B) B (listing n.up W.up G.up K.up B.up index)
def named (w g b j:ℕ) (Q:List Bool):Input:=
  RawFamily.binarySource (by decide:6≤252) (knobs Q.length w g b (Code.width w g) j) Q

theorem found_name (n W G K B:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap U:ℕ) (O:Owners w g b)
    (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool)
    (labels:b≤w+g) (wi:W.eval v=w) (gs:G.eval v=g) (bs:K.eval v=b) (bw:B.eval v=Code.width w g)
    (size:n.eval v=(query O p j o Y).length) (room:n.eval v+1≤U) (fit:n.eval v≤cap)
    (grid:Powers m ((powerBase n).eval v) (n.eval v) cap) (all_:view m 0 (n.eval v)=query O p j o Y):
    text_ U m cap (readName n W G K B) v=Fields.bits (named w g b j.val (query O p j o Y)):=by
  let src:=sourceFile O p o;let field_:=Code.field (Code.width w g) j.val;let ps:=List.ofFn Y
  let Q:=query O p j o Y;let e:=extend v j.val
  have bound:=small_parameters O p j o Y labels
  have hiw:w≤n.eval v:=by have h:=bound 0;change w<(query O p j o Y).length+1 at h;omega
  have hig:g≤n.eval v:=by have h:=bound 1;change g<(query O p j o Y).length+1 at h;omega
  have hib:b≤n.eval v:=by have h:=bound 2;change b<(query O p j o Y).length+1 at h;omega
  have wide:Code.width w g≤n.eval v:=by have h:=bound 3;change Code.width w g<(query O p j o Y).length+1 at h;omega
  have idlen:field_.length=Code.width w g:=Code.field_length ..
  have fsize:src.length+field_.length≤n.eval v:=by rw [size];change _≤(src++(field_++ps)).length;rw [List.length_append,List.length_append];omega
  have bfit:b≤2^Code.width w g:=by have:=Code.room w g;omega
  have u:(unitCount W G).eval v=w+g:=congrArg₂ Nat.add wi gs
  have pos:(nameAt W G B).eval v=src.length:=by rw [nameAt,after_value,(position_values G B v gs bw).2,u,bw];exact (source_shape O p o bfit).2.2.2.symm
  have val:view m src.length (Code.width w g)=field_:=by
    have whole:view m 0 (src++(field_++ps)).length=src++(field_++ps):=by change view m 0 (query O p j o Y).length=query O p j o Y;rw [←size];exact all_
    have rem:=(view_split m 0 src (field_++ps) whole).2
    rw [Nat.zero_add] at rem
    simpa only [idlen] using (view_split m src.length field_ ps rem).1
  let body:=listing n.up W.up G.up K.up B.up index
  have parse:=field_bind (powerBase n) n (nameAt W G B) B body v m cap U j.val grid (by rwa [bw]) (j.isLt.le.trans hib) room
    (by rw [pos,bw];omega) (by rw [bw];exact j.isLt.trans_le bfit) (by rw [pos,bw];exact val)
  let xs:=listed n.up W.up G.up K.up B.up (index:Term (k+1))
  have vals:(fun i=>(xs i).eval e)=knobs Q.length w g b (Code.width w g) j.val:=by
    funext i;fin_cases i
    · exact (Term.lifted ..).trans size
    · exact (Term.lifted ..).trans wi
    · exact (Term.lifted ..).trans gs
    · exact (Term.lifted ..).trans bs
    · exact (Term.lifted ..).trans bw
    · exact index_value v j.val
  have small:∀i,(xs i).eval e≤U:=by
    intro i;have cell:=congrFun vals i;change (xs i).eval e=_ at cell;rw [cell];fin_cases i
    · change Q.length≤U;change n.eval v=Q.length at size;omega
    · change w≤U;omega
    · change g≤U;omega
    · change b≤U;omega
    · change Code.width w g≤U;omega
    · change j.val≤U;have:=j.isLt;omega
  have tail_:=interval_ (.constant 0) n.up U e m cap (by rw [Term.lifted];omega) (by change 0+n.up.eval e≤cap;rw [Term.lifted];omega)
  rw [Term.lifted] at tail_;change text_ U m cap (interval (.constant 0) n.up) e=view m 0 (n.eval v) at tail_;rw [all_] at tail_
  exact parse.trans ((NativeGraphFrame.framed (by decide:6≤252) xs (interval (.constant 0) n.up) e m cap U small).trans (by rw [vals,tail_];rfl))

theorem named_query:∃D:Decider,∃a:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D a f (fun n=>C*(n+1)^e) ∧
    ∀{w g b:ℕ} (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool),b≤w+g→
      f (withNumbers w g b (query O p j o Y))=named w g b j.val (query O p j o Y):=by
  let n:Term 5:=.var 0;let base:=powerBase n;let cap:=PermissionExposedPublicPowers.top base n
  let script:=readName n (.var 1) (.var 2) (.var 3) (.var 4)
  obtain ⟨D,a,f,C,e,run_,write⟩:=physical (by decide:5≤252) (family base n) script (succT n) cap
  refine ⟨D,a,f,C,e,run_,?_⟩;intro w g b O p j o Y labels
  let Q:=query O p j o Y;let v:=Emit.values Q.length w g b (Code.width w g)
  let m:=rows 0 (memory Q) ((family base n).rows v)
  obtain ⟨book,keep⟩:=power_grid base n v (memory Q)
  have before:n.eval v≤base.eval v:=by rw [power_base];omega
  have room:base.eval v≤cap.eval v:=Nat.le_add_right .. 
  have done_:=found_name n (.var 1) (.var 2) (.var 3) (.var 4) v m (cap.eval v) ((succT n).eval v) O p j o Y labels rfl rfl rfl rfl rfl le_rfl
    (before.trans room) book ((view_stable _ _ _ _ _ keep (by omega)).trans (memory_view Q))
  have actual:=write v Q (show 0<n.eval v+1 from Nat.zero_lt_succ _)
  rw [←Fields.word_bits (f _),←Fields.word_bits (named _ _ _ _ _)];exact congrArg Fields.word (actual.trans done_)

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.named_query

