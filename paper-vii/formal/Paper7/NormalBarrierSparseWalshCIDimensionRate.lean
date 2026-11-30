import Paper7.NormalBarrierSparseWalshCIExecutionRate

/-! The remaining factors in the execution bound are uniform
polynomials in the original number of wires and gates for fixed t.
The sparsity cap is absent from their exponent and coefficients. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Work
open QuadraticVerifier Condenser Parameters CircuitEncoding

def shape (t w g : ℕ) := q t 128 w+4*(w+4)+4*(g+2)^2+20
def sourceSize (w g : ℕ) := w+g+10
def seedConst (t : ℕ) := 770^(2*(t+1))
def exponent (t : ℕ) := 4*(t+1)

theorem source_seed (t w g v : ℕ) (vmax : v≤w+1) :
    q t 128 v≤seedConst t*(sourceSize w g)^exponent t := by
  let P:=sourceSize w g
  have large:1≤P:=by unfold P sourceSize;omega
  have bound:v+4≤P:=by unfold P sourceSize;omega
  have sq:=Nat.pow_le_pow_left bound 2
  have pos:1≤P^2:=Nat.one_le_pow _ _ (by omega)
  have bu : 2*budget 128 v≤770*P^2:=by unfold budget;nlinarith only [sq,pos]
  have rate:=(seed_bound t 128 v).trans (Nat.pow_le_pow_left bu (2*(t+1)))
  rw [mul_pow,←pow_mul] at rate
  simpa only [seedConst,exponent,show 2*(2*(t+1))=4*(t+1) by ring] using rate

theorem source_shape (t w g v : ℕ) (vmax : v≤w+1) :
    shape t v g+1≤(seedConst t+30)*(sourceSize w g)^exponent t := by
  let P:=sourceSize w g
  let U:=P^exponent t
  have l:1≤P:=by dsimp [P,sourceSize];omega
  have e:2≤exponent t:=by unfold exponent;omega
  have grow:P^2≤U:=Nat.pow_le_pow_right (by omega) e
  have onePow : P≤P^2 := by simpa using (Nat.pow_le_pow_right (by omega : 0<P) (by decide : 1≤2) : P^1≤P^2)
  have s:P≤U:=onePow.trans grow
  have big:1≤U:=l.trans s
  have a:v+4≤P:=by dsimp [P,sourceSize];omega
  have gs:g+2≤P:=by dsimp [P,sourceSize];omega
  have b: (g+2)^2≤U:=(Nat.pow_le_pow_left gs 2).trans grow
  have q_:=source_seed t w g v vmax
  change q t 128 v≤seedConst t*U at q_
  change q t 128 v+4*(v+4)+4*(g+2)^2+20+1≤(seedConst t+30)*U
  nlinarith only [q_,a,s,b,big]

theorem circuit_bound (t s : ℕ) (c : Circuit (Fin w)) (tp : 0<t) (sp : 0<s) :
    let v:=(prepare w).width
    let k:=min s (2^v)
    (circuitExecution t s c).2≤
      bins t 128 v k*(10^8*(shape t v c.gates+1)^12) := by
  let v:=(prepare w).width
  let k:=min s (2^v)
  let p:=shape t v c.gates
  let D:=q t 128 v
  let d_:=d t 128 v
  let m_:=m t 128 v k
  let b_:=b t 128 v
  let n:=3^outer v
  let V:=(c.gates+2)^2*4+w+2
  have kp:0<k:=lt_min sp (Nat.two_pow_pos _)
  have kc:k≤2^v:=min_le_right ..
  have dim : w≤v:=(prepared (predicate c)).2.1
  have dsmall:d_≤D:=Nat.le_of_lt Nat.lt_two_pow_self
  have bsmall:b_≤d_:=by unfold b_ d_ b d;gcongr;omega
  have msmall:m_≤v+4:= (Nat.add_le_add_right (Nat.div_le_self ..) 1).trans (by have:κ k≤v+3:=(entropy kp kc).2.2;omega)
  have nsmall:n≤3*(v+1):=(outer_bounds v).2
  have qsmall:D≤p:=by unfold D p shape;omega
  have vsmall:v≤p:=by unfold p shape;omega
  have ptr : (c.gates+2)^2*4+w+2≤p:=by dsimp [p,shape];omega
  have mcap:m_≤p:=by dsimp [p,shape];omega
  have ncap:n≤p:=by dsimp [p,shape];omega
  have bounds:=model_mono D d_ v n b_ m_ V p qsmall (dsmall.trans qsmall) vsmall ncap
    (bsmall.trans (dsmall.trans qsmall)) mcap ptr
  have sizeEq : 2^(m_*d_)=bins t 128 v k:=by unfold bins;rw [Nat.mul_comm]
  have all_:=(original_price t s c).trans (total_linear D d_ v n b_ m_ k V (grid_fits t 128 v k tp kp kc))
  rw [sizeEq] at all_
  exact all_.trans (Nat.mul_le_mul_left _ (bounds.trans (model_degree p)))

end Paper7.NormalBarrier.SparseWalshCI.Work
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.circuit_bound
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.source_shape
