import Paper7.CircuitFeedbackMatrix

namespace Paper7.CircuitBlocks.Feedback.Matrix
open Boundary.Source NativeBinary CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def layer (initial_:ℕ→ℕ→Bool):ℕ→ℕ→ℕ→Bool
  | 0=>initial_
  | i+1=>pivot (layer initial_ i) i

def slab (H U I:Term k):=labelBase H (U.times U) I
theorem slab_value (H U I:Term k) (v:Fin k→ℕ):(slab H U I).eval v=H.eval v+I.eval v*(U.eval v*U.eval v):=by rw [slab,labelBase_value,Term.times_value]

def stepBit (U O T A B:Term k):Formula k:=
  binary (· || ·) (cell O U A B) (binary (· && ·) (cell O U A T) (cell O U T B))

theorem step_value (U O T A B:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (dst:ℕ) (f:ℕ→ℕ→Bool)
    (a:A.eval v<U.eval v) (b:B.eval v<U.eval v) (t:T.eval v<U.eval v) (space:O.eval v+U.eval v*U.eval v≤dst)
    (data_:Board m (O.eval v) (U.eval v) (U.eval v) f):
    (stepBit U O T A B).Yields v m dst (pivot f (T.eval v) (A.eval v) (B.eval v)):=by
  apply binary_results _ _ _ (at_cell O U A B v m dst _ _ _ _ _ f rfl rfl rfl rfl a b space data_)
  exact binary_results _ _ _ (at_cell O U A T v m dst _ _ _ _ _ f rfl rfl rfl rfl a t space data_)
    (at_cell O U T B v m dst _ _ _ _ _ f rfl rfl rfl rfl t b space data_)

def advance (U H T:Term k):Family k:=
  let O:=slab H U T
  storeGrid U U (slab H U (plus1 T)) (stepBit U.up.up O.up.up T.up.up (line k) (col k))

theorem advanced (U H T:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (f:ℕ→ℕ→Bool) (t:T.eval v<U.eval v)
    (data_:Board m ((slab H U T).eval v) (U.eval v) (U.eval v) f):
    Frames m ((slab H U (plus1 T)).eval v) (U.eval v) (U.eval v) (pivot f (T.eval v)) (rows 0 m ((advance U H T).rows v)):=by
  let O:=slab H U T;let D:=slab H U (plus1 T)
  have room:O.eval v+U.eval v*U.eval v≤D.eval v:=by
    simp only [O,D,slab_value];change _≤H.eval v+(T.eval v+1)*(U.eval v*U.eval v);rw [Nat.succ_mul];omega
  apply stored_grid;intro i hi j hj
  simpa only [twice,li,co] using step_value U.up.up O.up.up T.up.up (line k) (col k) (inside v i j) m (D.eval v) f
    (by simpa only [li,twice] using hi) (by simpa only [co,twice] using hj) (by simpa only [twice] using t)
    (by simpa only [twice] using room) (by simpa only [twice] using data_)

def sweep (U H:Term k):Family k:=.each U (advance U.up H.up (last k))

theorem swept (U H:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (f:ℕ→ℕ→Bool)
    (data_:Board m (H.eval v) (U.eval v) (U.eval v) f):
    let out:=rows 0 m ((sweep U H).rows v)
    Board out ((slab H U U).eval v) (U.eval v) (U.eval v) (layer f (U.eval v)) ∧ agree (H.eval v) out m:=by
  let n:=U.eval v;let a:=H.eval v
  let state_:=fun i z=>Board z (a+i*(n*n)) n n (layer f i) ∧ agree a z m
  have init:state_ 0 m:=⟨by simpa only [Nat.zero_mul,Nat.add_zero,layer] using data_,fun _ _=>rfl⟩
  have run_:=loop U (advance U.up H.up (last k)) v m state_ init (by
    intro i hi old prev;let e:=CounterCode.Stmt.Emitter.extend v i
    have sh:(slab H.up U.up (last k)).eval e=a+i*(n*n):=by simp only [slab_value,e,Term.lifted,last_value];rfl
    have nx:(slab H.up U.up (plus1 (last k))).eval e=a+(i+1)*(n*n):=by
      rw [slab_value];change H.up.eval e+((last k).eval e+1)*(U.up.eval e*U.up.eval e)=_;simp only [e,Term.lifted,last_value];rfl
    have vals:=advanced U.up H.up (last k) e old (layer f i) (by simpa only [e,Term.lifted,last_value] using hi)
      (by simpa only [sh,e,Term.lifted] using prev.1)
    refine ⟨?_,fun j hj=>(vals.2 j (by rw [nx];change j<a at hj;omega)).trans (prev.2 j hj)⟩
    simpa only [nx,e,Term.lifted,last_value,layer] using vals.1)
  change Board _ _ _ _ _ ∧ _
  rw [slab_value];exact run_

end Paper7.CircuitBlocks.Feedback.Matrix
#print axioms Paper7.CircuitBlocks.Feedback.Matrix.swept

