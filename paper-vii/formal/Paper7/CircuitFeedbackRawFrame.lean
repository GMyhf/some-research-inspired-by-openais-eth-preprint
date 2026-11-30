import Paper7.CircuitFeedbackRawHeader
import Paper7.CircuitFeedbackPrepared
import Paper7.NativeGraphRawFrame

namespace Paper7.CircuitBlocks.Feedback.Search.Raw
open SharedCircuit TruthCNF Boundary Boundary.Source Boundary.Emit NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionExposedPublicPowers
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

def size (G B:Term k):Term k:=
  ((G.times ((Term.constant 6).plus (B.plus B))).plus ((B.plus B).plus (B.plus B))).plus (.constant 1)
theorem size_value (G B:Term k) (v:Fin k→ℕ):(size G B).eval v=G.eval v*(6+2*B.eval v)+4*B.eval v+1:=by
  change (G.times ((Term.constant 6).plus (B.plus B))).eval v+(B.eval v+B.eval v+(B.eval v+B.eval v))+1=_
  rw [Term.times_value];change G.eval v*(6+(B.eval v+B.eval v))+(B.eval v+B.eval v+(B.eval v+B.eval v))+1=_;ring

def dims (W G B K H:Term k):Fin 6→Term k:=![size G B,W,G,B,K,H]
def bundle (W G B K H:Term k):Plan k:=
  NativeGraphFrame.frame (by decide:6≤252) (fun j=>NativeGraphFrame.unary (by decide) j (dims W G B K H j)) (interval (succT W) (size G B))

structure Ready (n:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (cap U w g B k h:ℕ) (xs:List Bool):Prop where
  header:Header m (n.eval v) w g B k h xs
  grid:Powers m ((powerBase n).eval v) (n.eval v) cap
  plenty:n.eval v+1≤U
  space:(powerBase n).eval v≤cap
  limits:k≤w+g
  heights:h≤w
  bits:w+g+2<2^B

theorem Ready.lift {n:Term d} {v:Fin d→ℕ} {m:ℤ→Bool} {cap U w g B k h:ℕ} {xs:List Bool}
    (r:Ready n v m cap U w g B k h xs) (i:ℕ):Ready n.up (extend v i) m cap U w g B k h xs:=by
  rcases r with ⟨data_,book,a,b,c,e,f⟩
  exact ⟨by rwa [Term.lifted],by simpa only [power_base,Term.lifted] using book,by rwa [Term.lifted],
    by simpa only [power_base,Term.lifted] using b,c,e,f⟩

theorem bundled (N W G T K H:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (cap U w g B k h:ℕ) (xs:List Bool)
    (r:Ready N v m cap U w g B k h xs) (wi:W.eval v=w) (gs:G.eval v=g) (bytes:T.eval v=B) (guess:K.eval v=k) (height:H.eval v=h):
    text_ U m cap (bundle W G T K H) v=Fields.bits (RawFamily.binarySource (by decide:6≤252) (values xs.length w g B k h) xs):=by
  have sz:(size G T).eval v=xs.length:=by rw [size_value,gs,bytes,r.header.size_]
  have start:(succT W).eval v=w+1:=congrArg (·+1) wi
  have params_:(fun i=>(dims W G T K H i).eval v)=values xs.length w g B k h:=by
    funext i;fin_cases i
    · exact sz
    · exact wi
    · exact gs
    · exact bytes
    · exact guess
    · exact height
  have full:=r.header.length_;have enough:=r.plenty;have space:=r.space;rw [power_base] at space
  have names:=r.header.names;have kb:=r.limits;have hb:=r.heights
  have small:∀i,(dims W G T K H i).eval v≤U:=by
    intro i;have eq:=congrFun params_ i;change (dims W G T K H i).eval v=_ at eq;rw [eq];fin_cases i
    · change xs.length≤U;omega
    · change w≤U;omega
    · change g≤U;omega
    · change B≤U;omega
    · change k≤U;omega
    · change h≤U;omega
  have body:=interval_ (succT W) (size G T) U v m cap (by rw [sz];omega) (by rw [start,sz];omega)
  rw [start,sz,r.header.data] at body
  exact (NativeGraphFrame.framed (by decide:6≤252) (dims W G T K H) _ v m cap U small).trans (by rw [params_,body])

def finish (N W G B:Term k):Plan k:=
  let pos:=(succT W).plus (size G B);let base:=powerBase N
  bindField base N pos B (bindField base.up N.up (pos.plus B).up B.up (bundle W.up.up G.up.up B.up.up index.up index))

theorem finished (N W G T:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (cap U w g B k h:ℕ) (xs:List Bool)
    (r:Ready N v m cap U w g B k h xs) (wi:W.eval v=w) (gs:G.eval v=g) (bytes:T.eval v=B):
    text_ U m cap (finish N W G T) v=Fields.bits (RawFamily.binarySource (by decide:6≤252) (values xs.length w g B k h) xs):=by
  let pos:=(succT W).plus (size G T);let base:=powerBase N;let second:=(pos.plus T).up
  let e:=extend v k;let io:=bundle W.up.up G.up.up T.up.up index.up index
  let tail_:=bindField base.up N.up second T.up io
  have sz:(size G T).eval v=xs.length:=by rw [size_value,gs,bytes,r.header.size_]
  have p:pos.eval v=w+1+xs.length:=by change W.eval v+1+(size G T).eval v=_;rw [wi,sz]
  have j:second.eval e=w+1+xs.length+B:=by rw [Term.lifted];change pos.eval v+T.eval v=_;rw [p,bytes]
  have names:=r.header.names;have whole:=r.header.length_;have hi:=r.space;rw [power_base] at hi
  have kl:=r.limits;have hl:=r.heights;have pw:=r.bits
  have step:=field_bind base N pos T tail_ v m cap U k r.grid (by rw [bytes];omega) (by omega) r.plenty
    (by rw [p,bytes];omega) (by rw [bytes];omega) (by rw [p,bytes];exact r.header.limit)
  have next_:=field_bind base.up N.up second T.up io e m cap U h (by simpa only [e,Term.lifted] using r.grid)
    (by rw [Term.lifted,Term.lifted,bytes];omega) (by rw [Term.lifted];omega) (by rw [Term.lifted];exact r.plenty)
    (by rw [j,Term.lifted,bytes];omega) (by rw [Term.lifted,bytes];omega) (by rw [j,Term.lifted,bytes];exact r.header.height)
  have final_:=bundled N.up.up W.up.up G.up.up T.up.up index.up index (extend e h) m cap U w g B k h xs ((r.lift k).lift h)
    (by simpa only [e,Term.lifted] using wi) (by simpa only [e,Term.lifted] using gs) (by simpa only [e,Term.lifted] using bytes)
    (by rw [Term.lifted,index_value]) (index_value ..)
  exact step.trans (next_.trans final_)

end Paper7.CircuitBlocks.Feedback.Search.Raw
#print axioms Paper7.CircuitBlocks.Feedback.Search.Raw.finished

