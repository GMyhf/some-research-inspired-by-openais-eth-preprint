import Paper7.NativeDfsLagrangeInner
import Paper7.NativeDfsLagrangeAccumulate

/-! A single fixed register program writes the product pages and
reduces the sampled polynomial one point at a time for all degrees. -/
noncomputable section
namespace Paper7.NativeDfsLagrange
open NativeDfsRing WordSimulation.MultiTape CounterCode.Stmt.Emitter Polynomial Finset
open scoped Polynomial BigOperators
variable {R:Type} [CommRing R]

theorem formula_value (e w ell N d i k c:ℕ) (nt dt it kt ct:Term h) (v:Fin h→ℕ) (x y:ℕ→R)
    (nn:nt.eval v=N) (dd:dt.eval v=d) (ii:it.eval v=i) (kk:kt.eval v=k) (cc:ct.eval v=c)
    (hi:i<N) (hk:k<N+2) (hc:c<d+1):
    Means e w ell v (model e w ell N d x y) (addr N d i k c) (formula nt dt it kt ct) (entry e w ell N x y i k c):=by
  unfold formula
  by_cases z:k=0
  · apply Means.yes (a:=kt) (b:=.constant 0) (kk.trans z)
    simpa only [z,cc] using first_value e w ell N d i ct v x y
  · apply Means.no (a:=kt) (b:=.constant 0) (by change kt.eval v≠0;rw [kk];exact z)
    have stop_:(offset nt 1).eval v=N+1:=congrArg (·+1) nn
    by_cases end_:k=N+1
    · apply Means.yes (a:=kt) (b:=offset nt 1) (kk.trans (end_.trans stop_.symm))
      simpa only [end_] using end_value e w ell N d i c nt dt it ct v x y nn dd ii cc hi hc
    · apply Means.no (a:=kt) (b:=offset nt 1) (by rw [kk,stop_];exact end_)
      obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero z
      exact inner_value e w ell N d i j c nt dt it kt ct v x y nn dd ii kk cc hi (by omega) hc

def ixT (h:ℕ):Term (h+1):=.var (Fin.last h)

theorem ix_value (v:Fin h→ℕ) (i:ℕ):(ixT h).eval (extend v i)=i:=by simp only [ixT,Term.eval,extend,Fin.lastCases_last]

def line (N d i k:Term h):Family h:=.each (offset d 1)
  ((formula N.up d.up i.up k.up (ixT h)).code (atT N.up d.up i.up k.up (ixT h)))
def point (N d i:Term h):Family h:=.each (offset N 2) (line N.up d.up i.up (ixT h))
def program (N d:Term h):Family h:=.each N (point N.up d.up (ixT h))

theorem line_done (e w ell N d i k:ℕ) (nt dt it kt:Term h) (v:Fin h→ℕ) (x y:ℕ→R)
    (nn:nt.eval v=N) (dd:dt.eval v=d) (ii:it.eval v=i) (kk:kt.eval v=k) (hi:i<N) (hk:k<N+2)
    (s:ℕ→R) (seed:Prefix (addr N d i k 0) s (model e w ell N d x y)):
    Prefix (addr N d i (k+1) 0) (runR e w ell ((line nt dt it kt).rows v) s) (model e w ell N d x y):=by
  let m:=model e w ell N d x y;let ix:=ixT h
  let p:=formula nt.up dt.up it.up kt.up ix;let a:=atT nt.up dt.up it.up kt.up ix
  let f:=fun c=>(p.code a).rows (extend v c)
  let begin_:=addr N d i k 0
  have index_ (c:ℕ):ix.eval (extend v c)=c:=ix_value ..
  have step (c:ℕ) (hc:c<d+1) (t:ℕ→R) (old:Prefix (begin_+1*c) t m):Prefix (begin_+1*(c+1)) (runR e w ell (f c) t) m:=by
    let v':=extend v c
    have vn:nt.up.eval v'=N:=(Term.lifted ..).trans nn
    have vd:dt.up.eval v'=d:=(Term.lifted ..).trans dd
    have vi:it.up.eval v'=i:=(Term.lifted ..).trans ii
    have vk:kt.up.eval v'=k:=(Term.lifted ..).trans kk
    have vc:ix.eval v'=c:=index_ c
    have dest:a.eval v'=addr N d i k c:=by rw [show a=atT nt.up dt.up it.up kt.up ix from rfl,location,vn,vd,vi,vk,vc]
    have val_:=formula_value e w ell N d i k c nt.up dt.up it.up kt.up ix v' x y vn vd vi vk vc hi hk hc
    have num:a.eval v'=begin_+1*c:=by rw [dest];simp [begin_,addr]
    have eval_:p.value e w ell v' m=m (a.eval v'):=by rw [dest];exact val_.2.trans (cell _ _ _ _ _ _ _ _ _ _ hk hc).symm
    have next_:=p.next e w ell a v' t m (zero_model ..) (dest ▸ Nat.zero_lt_of_lt (strict0 ..)) (dest ▸ val_.1) (num ▸ old) eval_
    rw [num] at next_;simpa only [Nat.mul_one,Nat.one_mul,Nat.add_assoc] using next_
  have all_:=consecutive e w ell (d+1) begin_ 1 f s m seed step
  have count:(offset dt 1).eval v=d+1:=congrArg (·+1) dd
  have finish:begin_+1*(d+1)=addr N d i (k+1) 0:=by dsimp [begin_,addr];ring
  rw [line,Family.rows,count,←finish];exact all_

theorem point_done (e w ell N d i:ℕ) (nt dt it:Term h) (v:Fin h→ℕ) (x y:ℕ→R)
    (nn:nt.eval v=N) (dd:dt.eval v=d) (ii:it.eval v=i) (hi:i<N)
    (s:ℕ→R) (seed:Prefix (addr N d i 0 0) s (model e w ell N d x y)):
    Prefix (addr N d (i+1) 0 0) (runR e w ell ((point nt dt it).rows v) s) (model e w ell N d x y):=by
  let ix:=ixT h;let f:=fun k=>(line nt.up dt.up it.up ix).rows (extend v k)
  let m:=model e w ell N d x y;let begin_:=addr N d i 0 0
  have loc (k:ℕ):begin_+(d+1)*k=addr N d i k 0:=by dsimp [begin_,addr];ring
  have step (k:ℕ) (hk:k<N+2) (t:ℕ→R) (old:Prefix (begin_+(d+1)*k) t m):Prefix (begin_+(d+1)*(k+1)) (runR e w ell (f k) t) m:=by
    rw [loc] at old ⊢;exact line_done e w ell N d i k _ _ _ ix (extend v k) x y
      ((Term.lifted ..).trans nn) ((Term.lifted ..).trans dd) ((Term.lifted ..).trans ii) (ix_value ..) hi hk t old
  have all_:=consecutive e w ell (N+2) begin_ (d+1) f s m seed step
  have count:(offset nt 2).eval v=N+2:=congrArg (·+2) nn
  have finish:begin_+(d+1)*(N+2)=addr N d (i+1) 0 0:=by dsimp [begin_,addr];ring
  rw [point,Family.rows,count,←finish];exact all_

theorem computed (e w ell:ℕ) (nt dt:Term h) (v:Fin h→ℕ) (x y s:ℕ→R)
    (seed:Prefix (base (nt.eval v)) s (model e w ell (nt.eval v) (dt.eval v) x y)):
    let N:=nt.eval v;let d:=dt.eval v
    Prefix (addr N d N 0 0) (runR e w ell ((program nt dt).rows v) s) (model e w ell N d x y):=by
  let N:=nt.eval v;let d:=dt.eval v;let ix:=ixT h
  let f:=fun i=>(point nt.up dt.up ix).rows (extend v i)
  let m:=model e w ell N d x y;let stride:=(d+1)*(N+2)
  have loc (i:ℕ):base N+stride*i=addr N d i 0 0:=by dsimp [stride,addr];ring
  have step (i:ℕ) (hi:i<N) (t:ℕ→R) (old:Prefix (base N+stride*i) t m):Prefix (base N+stride*(i+1)) (runR e w ell (f i) t) m:=by
    rw [loc] at old ⊢;exact point_done e w ell N d i _ _ ix (extend v i) x y (Term.lifted ..) (Term.lifted ..) (ix_value ..) hi t old
  have all_:=consecutive e w ell N (base N) stride f s m seed step
  rw [loc] at all_;exact all_
end Paper7.NativeDfsLagrange
#print axioms Paper7.NativeDfsLagrange.computed
