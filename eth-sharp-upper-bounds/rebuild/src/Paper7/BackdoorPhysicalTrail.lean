import Paper7.BackdoorPhysicalMask
import Paper7.BackdoorPhysicalCarry

namespace Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan
open Logic CircuitBlocks.Boundary CircuitBlocks.Boundary.Source CircuitBlocks.Boundary.BlockEntry
open NativeBinary CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

structure Layout (k:ℕ) where
  N:Term k
  S:Term k
  height:Term k
  table_:Term k
  allow:Term k
  ones:Term k
  twos:Term k
  live:Term k
  scratch:Term k

def Layout.file (l:Layout k):File k:=⟨l.N,l.S,l.table_,l.live.plus (.constant 1)⟩
def Layout.command (l:Layout k) (j:Term k):Command k:=⟨l.allow,l.ones.plus j,l.twos.plus j⟩
def Layout.up (l:Layout k):Layout (k+1):=⟨l.N.up,l.S.up,l.height.up,l.table_.up,l.allow.up,l.ones.up,l.twos.up,l.live.up,l.scratch.up⟩
structure Fits (l:Layout k) (v:Fin k→ℕ) (L:Input n r) (ds:List (Fin 3)):Prop where
  N:l.N.eval v=n
  S:l.S.eval v=(occurrences L).length
  height:l.height.eval v=ds.length
  table_:l.table_.eval v+(occurrences L).length*n≤l.live.eval v
  allow:l.allow.eval v+n≤l.live.eval v
  ones:l.ones.eval v+ds.length≤l.live.eval v
  twos:l.twos.eval v+ds.length≤l.live.eval v
  free:l.live.eval v+1+n≤l.scratch.eval v

def flagAt (ds:List (Fin 3)) (d:Fin 3) (i:ℕ):Bool:=decide (Trits.digit ds i=d)
structure DataBits (l:Layout k) (v:Fin k→ℕ) (m:ℤ→Bool) (L:Input n r) (A:Support n) (ds:List (Fin 3)):Prop where
  terms:Board m (l.table_.eval v) (occurrences L).length n (Data.incidence L)
  allow:Line m (l.allow.eval v) n (memAt A)
  ones:Line m (l.ones.eval v) ds.length (flagAt ds 1)
  twos:Line m (l.twos.eval v) ds.length (flagAt ds 2)

structure Register (l:Layout k) (v:Fin k→ℕ) (m:ℤ→Bool) (s:State n):Prop where
  live:m (l.live.eval v)=s.1
  mask:Line m (l.live.eval v+1) n (memAt s.2)

theorem DataBits.keep {l:Layout k} {L:Input n r} {A:Support n} {ds:List (Fin 3)} (fit:Fits l v L ds)
    (data_:DataBits l v m L A ds) (same:agree (l.live.eval v) z m):DataBits l v z L A ds:=
  ⟨data_.terms.retain fit.table_ same,data_.allow.keep fit.allow same,data_.ones.keep fit.ones same,data_.twos.keep fit.twos same⟩

theorem Fits.read_ {l:Layout k} {L:Input n r} {A:Support n} {s:State n} {ds:List (Fin 3)} (fit:Fits l v L ds)
    (data_:DataBits l v m L A ds) (state_:Register l v m s):Read l.file v m (l.scratch.eval v) L s.2:=by
  have a:=fit.free;exact ⟨fit.N,fit.S,fit.table_.trans (by omega),fit.free,data_.terms,state_.mask⟩

theorem Fits.command {l:Layout k} {L:Input n r} {A:Support n} {ds:List (Fin 3)} (fit:Fits l v L ds)
    (data_:DataBits l v m L A ds) (j:Term k) (hj:j.eval v<ds.length):Ready (l.command j) v m (l.scratch.eval v) A (Trits.digit ds (j.eval v)):=by
  have a:=fit.free;have o:=fit.ones;have t:=fit.twos
  refine ⟨fit.allow.trans (by omega),?_,?_,data_.allow,data_.ones _ hj,data_.twos _ hj⟩
  · change l.ones.eval v+j.eval v<l.scratch.eval v;omega
  · change l.twos.eval v+j.eval v<l.scratch.eval v;omega

theorem Fits.up {l:Layout k} {L:Input n r} {ds:List (Fin 3)} (fit:Fits l v L ds) (i:ℕ):Fits l.up (extend v i) L ds:=by
  constructor <;>simp only [Layout.up,Term.lifted] <;>first |exact fit.N|exact fit.S|exact fit.height|exact fit.table_|exact fit.allow|exact fit.ones|exact fit.twos|exact fit.free
theorem DataBits.up {l:Layout k} {L:Input n r} {A:Support n} {ds:List (Fin 3)} (h:DataBits l v m L A ds) (i:ℕ):DataBits l.up (extend v i) m L A ds:=by
  constructor <;>simp only [Layout.up,Term.lifted] <;>first |exact h.terms|exact h.allow|exact h.ones|exact h.twos
theorem Register.up {l:Layout k} {s:State n} (h:Register l v m s) (i:ℕ):Register l.up (extend v i) m s:=by
  constructor <;>simp only [Layout.up,Term.lifted] <;>first |exact h.live|exact h.mask

def body (l:Layout k):Family (k+1):=commitHop l.up.file (l.up.command (last k)) l.live.up l.scratch.up
def follow (l:Layout k):Family k:=.each l.height (body l)
theorem followed (l:Layout k) (v:Fin k→ℕ) (m:ℤ→Bool) (L:Input n r) (A:Support n) (ds:List (Fin 3)) (s:State n)
    (fit:Fits l v L ds) (data_:DataBits l v m L A ds) (current:Register l v m s):
    let out:=rows 0 m ((follow l).rows v)
    Register l v out (steps L A ds s) ∧ agree (l.live.eval v) out m:=by
  let p:=fun i z=>Register l v z (steps L A (ds.take i) s) ∧ agree (l.live.eval v) z m
  have init:p 0 m:=by exact ⟨current,fun _ _=>rfl⟩
  have run_:=RankReduction.Physical.GateQueries.loop l.height (body l) v m p init (by
    intro i hi z old
    have small:=hi.trans_eq fit.height;    let si:=steps L A (ds.take i) s
    have orig:=data_.keep fit old.2;have a:=fit.up i;have raw:=orig.up i;have reg:=old.1.up i
    have cmd:=a.command raw (last k) (by rw [last_value];exact small)
    have done_:=committed (l.live.up) (l.scratch.up) (a.read_ raw reg) cmd a.free reg.live
    have st:steps L A (ds.take (i+1)) s=step L A ds[i] si:=by rw [List.take_succ_eq_append_getElem small,steps,List.foldl_append];rfl
    change Register l v _ (steps L A (ds.take (i+1)) s) ∧ _;rw [st]
    have on_:=done_.1;have mask:=done_.2.1
    simp only [Term.lifted,last_value,Trits.digit_at ds i small] at on_ mask
    refine ⟨⟨on_,mask⟩,?_⟩;intro j early
    exact (done_.2.2 j (by rw [Term.lifted];have:=fit.free;omega) (Or.inl (by rwa [Term.lifted]))).trans (old.2 j early))
  simpa only [p,fit.height,List.take_length] using run_

end Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan.followed
