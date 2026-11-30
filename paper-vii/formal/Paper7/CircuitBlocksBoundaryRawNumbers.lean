import Paper7.CircuitBlocksBoundaryRawHeaders
import Paper7.CircuitBlocksBoundaryMachine
import Paper7.NativeGraphRawFrame

namespace Paper7.CircuitBlocks.Boundary.Emit
open Source SharedCircuit TruthCNF CircuitEncoding NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionExposedPublicPowers
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

def ticks (n b bw w g:Term k):Fin 5→Term k:=![(n.minus (succT b)),w,g,b,bw]
def bundle (n b bw w g:Term k):Plan k:=
  NativeGraphFrame.frame (by decide:5≤252) (fun i=>NativeGraphFrame.unary (by decide) i (ticks n b bw w g i))
    (interval (succT b) (n.minus (succT b)))

theorem bundled (n c bw x y:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap U w g b B:ℕ) (xs:List Bool)
    (known:Header m (n.eval v) w g b B xs) (cb:c.eval v=b) (sz:bw.eval v=B) (wx:x.eval v=w) (gy:y.eval v=g)
    (room:n.eval v≤U) (space:n.eval v≤cap):
    text_ U m cap (bundle n c bw x y) v=Fields.bits (RawFamily.binarySource (by decide:5≤252) (values xs.length w g b B) xs):=by
  have a:(succT c).eval v=b+1:=congrArg (·+1) cb
  have len:(n.minus (succT c)).eval v=xs.length:=by change n.eval v-(succT c).eval v=_;rw [a,known.size];omega
  have args_:(fun j=>(ticks n c bw x y j).eval v)=values xs.length w g b B:=by
    funext j;fin_cases j
    · exact len
    · exact wx
    · exact gy
    · exact cb
    · exact sz
  have bounds:=known.prefix_;have names:=known.data;have size_:=known.size
  have small:∀j,(ticks n c bw x y j).eval v≤U:=by
    intro j;have cell:=congrFun args_ j;change (ticks n c bw x y j).eval v=_ at cell;rw [cell]
    fin_cases j
    · change xs.length≤U;omega
    · change w≤U;omega
    · change g≤U;omega
    · change b≤U;omega
    · change B≤U;omega
  have file_:=interval_ (succT c) (n.minus (succT c)) U v m cap (by rw [len];omega) (by rw [a,len,←size_];exact space)
  rw [a,len,known.payload] at file_
  exact (NativeGraphFrame.framed (by decide:5≤252) (ticks n c bw x y) _ v m cap U small).trans (by rw [args_,file_])

def fieldStart (b bw:Term k):=(succT b).plus (succT bw)
def numbers (n b bw:Term k):Plan k:=
  let pos:=fieldStart b bw;let pow:=powerBase n
  bindField pow n pos bw (bindField pow.up n.up (pos.plus bw).up bw.up (bundle n.up.up b.up.up bw.up.up index.up index))

theorem measured (n c bw:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap U w g b:ℕ) (xs:List Bool)
    (known:Header m (n.eval v) w g b (Code.width w g) xs) (cb:c.eval v=b) (sz:bw.eval v=Code.width w g)
    (grid:Powers m ((powerBase n).eval v) (n.eval v) cap) (room:n.eval v+1≤U) (space:n.eval v≤cap):
    text_ U m cap (numbers n c bw) v=Fields.bits (RawFamily.binarySource (by decide:5≤252) (values xs.length w g b (Code.width w g)) xs):=by
  let W:=Code.width w g;let pow:=powerBase n;let pos:=fieldStart c bw;let next:=(pos.plus bw).up
  let final_:=bundle n.up.up c.up.up bw.up.up index.up index
  let step_:=bindField pow.up n.up next bw.up final_;let e:=extend v w
  have small:=known.prefix_;have inputs:=known.data;have sizes:=known.size
  have end_:pos.eval v=b+1+(W+1):=by change c.eval v+1+(bw.eval v+1)=_;rw [cb,sz]
  have gpos:next.eval e=b+1+(W+1)+W:=by rw [Term.lifted];change pos.eval v+bw.eval v=_;rw [end_,sz]
  have capW:=Code.room w g;change w+g+2<2^W at capW
  have wsize:bw.eval v≤n.eval v:=by rw [sz];omega
  have read1:=field_bind pow n pos bw step_ v m cap U w grid wsize (by omega) room (by rw [end_,sz];change b+1+(W+1)+W≤cap;omega)
    (by rw [sz];exact (show w<2^W by omega)) (by rw [end_,sz];exact known.inputs)
  have read2:=field_bind pow.up n.up next bw.up final_ e m cap U g (by simpa only [e,Term.lifted] using grid)
    (by simpa only [e,Term.lifted] using wsize) (by rw [Term.lifted];omega) (by rwa [Term.lifted])
    (by rw [gpos,Term.lifted,sz];exact small.trans space) (by rw [Term.lifted,sz];exact (show g<2^W by omega))
    (by rw [gpos,Term.lifted,sz];exact known.gates)
  have done_:=bundled n.up.up c.up.up bw.up.up index.up index (extend e g) m cap U w g b W xs
    (by simpa only [e,Term.lifted] using known) (by simpa only [e,Term.lifted] using cb) (by simpa only [e,Term.lifted] using sz)
    (by rw [Term.lifted,index_value]) (index_value ..) (by rw [Term.lifted,Term.lifted];omega) (by simpa only [e,Term.lifted] using space)
  exact read1.trans (read2.trans done_)

end Paper7.CircuitBlocks.Boundary.Emit
#print axioms Paper7.CircuitBlocks.Boundary.Emit.measured

