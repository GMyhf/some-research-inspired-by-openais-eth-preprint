import Paper7.QuadraticVerifierPhysicalGateCall
import Paper7.QuadraticVerifierPhysicalGateLowWeight

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def axis (e : Board k):=(e.W.plus e.T).plus (.constant 1)
def arity (e : Board k):=e.T.plus (.constant 1)
theorem axis_value (e : Board k) (v : Fin k→ℕ):(axis e).eval v=e.W.eval v+e.T.eval v+1:=rfl
theorem arity_value (e : Board k) (v : Fin k→ℕ):(arity e).eval v=e.T.eval v+1:=rfl
theorem axis_up (e : Board k) (v : Fin k→ℕ) (i : ℕ):(axis e.lift).eval (CounterCode.Stmt.Emitter.extend v i)=(axis e).eval v:=by
  simp only [axis_value,Board.lift,Term.lifted]

def line (e : Board k) (r a dst : Term k):Family k:=
  let i:=last k
  .each (axis e) (job e.lift r.up a.up i (dst.up.plus i))

theorem cache_line (e : Board k) (r a dst : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (s : Source w g)
    (dim : s.Dimensions e v) (fit : e.Fits v (dst.eval v)) (raw : s.Loaded e v m) (row_ : r.eval v≤e.T.eval v):
    let out:=rows 0 m ((line e r a dst).rows v)
    (∀j<(axis e).eval v,out (dst.eval v+j:ℕ)=s.probeBit (r.eval v) (a.eval v) j) ∧ agree (dst.eval v) out m:=by
  let F:=job e.lift r.up a.up (last k) (dst.up.plus (last k))
  have h:=batch (axis e) F v m (dst.eval v) 1 (fun j _=>s.probeBit (r.eval v) (a.eval v) j) (by
    intro j _ old prev
    let v':=CounterCode.Stmt.Emitter.extend v j
    have pos:(dst.up.plus (last k)).eval v'=dst.eval v+j:=by simp only [v',Term.plus,Term.eval,Bin.eval,last_value,Term.lifted]
    have next_:=one_job e.lift r.up a.up (last k) (dst.up.plus (last k)) v' old s (dim.lift s e v j)
      (fit.lift e v j _ |>.mono e.lift v' _ _ (by rw [pos];omega)) ((raw.stable s e v m old _ dim fit prev).lift s e v j old)
      (by simpa only [v',Board.lift,Term.lifted] using row_)
    constructor
    · intro h hh;have hz:h=0:=by omega
      simpa only [pos,v',Term.lifted,last_value,hz,Nat.mul_one,Nat.add_zero] using next_.1
    · simpa only [pos,Nat.mul_one] using next_.2)
  exact ⟨fun j hj=>by simpa only [Nat.mul_one,Nat.add_zero] using h.1 j hj 0 Nat.zero_lt_one,h.2⟩

def plane (e : Board k) (r dst : Term k):Family k:=
  let i:=last k
  .each (axis e) (line e.lift r.up i (labelBase dst.up (axis e).up i))

theorem cache_plane (e : Board k) (r dst : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (s : Source w g)
    (dim : s.Dimensions e v) (fit : e.Fits v (dst.eval v)) (raw : s.Loaded e v m) (row_ : r.eval v≤e.T.eval v):
    Frames m (dst.eval v) ((axis e).eval v) ((axis e).eval v) (s.probeBit (r.eval v)) (rows 0 m ((plane e r dst).rows v)):=by
  apply batch;intro i _ old prev
  let v':=CounterCode.Stmt.Emitter.extend v i
  let addr:=labelBase dst.up (axis e).up (last k)
  have pos:addr.eval v'=dst.eval v+i*(axis e).eval v:=by simp only [addr,labelBase_value,v',last_value,Term.lifted]
  have next_:=cache_line e.lift r.up (last k) addr v' old s (dim.lift s e v i)
    (fit.lift e v i _ |>.mono e.lift v' _ _ (by rw [pos];omega)) ((raw.stable s e v m old _ dim fit prev).lift s e v i old)
    (by simpa only [v',Board.lift,Term.lifted] using row_)
  simpa only [pos,v',axis_up,Term.lifted,last_value] using next_

def square (e : Board k):=(axis e).times (axis e)
def allJobs (e : Board k) (dst : Term k):Family k:=
  let i:=last k
  .each (arity e) (plane e.lift i (labelBase dst.up (square e).up i))

theorem cache_all (e : Board k) (dst : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (s : Source w g)
    (dim : s.Dimensions e v) (fit : e.Fits v (dst.eval v)) (raw : s.Loaded e v m):
    let H:=(axis e).eval v;let out:=rows 0 m ((allJobs e dst).rows v)
    (∀r<(arity e).eval v,∀a<H,∀b<H,out (dst.eval v+r*(H*H)+a*H+b:ℕ)=s.probeBit r a b) ∧ agree (dst.eval v) out m:=by
  let H:=(axis e).eval v
  let A:=fun r j=>s.probeBit r (j/H) (j%H)
  let F:=plane e.lift (last k) (labelBase dst.up (square e).up (last k))
  have posH:0<H:=Nat.zero_lt_succ _
  have area:(square e).eval v=H*H:=Term.times_value .. 
  have vmap:=batch (arity e) F v m (dst.eval v) (H*H) A (by
    intro r hr old prev
    let v':=CounterCode.Stmt.Emitter.extend v r
    let addr:=labelBase dst.up (square e).up (last k)
    have pos:addr.eval v'=dst.eval v+r*(H*H):=by simp only [addr,labelBase_value,v',Term.lifted,last_value,area]
    have h:=cache_plane e.lift (last k) addr v' old s (dim.lift s e v r)
      (fit.lift e v r _ |>.mono e.lift v' _ _ (by rw [pos];omega)) ((raw.stable s e v m old _ dim fit prev).lift s e v r old)
      (by simpa only [v',last_value,Board.lift,Term.lifted] using Nat.le_of_lt_succ hr)
    have hv:(axis e.lift).eval v'=H:=axis_up ..
    constructor
    · intro j hj;have slot:=h.1 (j/H) (by rw [hv];exact (Nat.div_lt_iff_lt_mul posH).mpr hj) (j%H) (by rw [hv];exact Nat.mod_lt _ posH)
      rw [hv,pos,last_value] at slot
      simpa only [A,Nat.add_assoc,Nat.div_add_mod'] using slot
    · simpa only [pos] using h.2)
  constructor
  · intro r hr a ha b hb
    have small:=within 0 H H a b ha hb
    have slot:=vmap.1 r hr (a*H+b) (by simpa only [Nat.zero_add] using small)
    have div_:(a*H+b)/H=a:=by rw [Nat.mul_comm a H,Nat.mul_add_div posH,Nat.div_eq_of_lt hb,Nat.add_zero]
    have mod_:(a*H+b)%H=b:=by rw [Nat.mul_add_mod',Nat.mod_eq_of_lt hb]
    simpa only [A,div_,mod_,Nat.add_assoc] using slot
  · exact vmap.2

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.cache_all
