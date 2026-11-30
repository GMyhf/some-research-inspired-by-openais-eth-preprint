import Paper7.WordMultiTapeAffineSetup

/-! A fixed counter kernel may be called with runtime affine arguments.
Its full physical argument setup and local-register cleanup are charged.
The output stays on the same append tape between invocations. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Call

def emptyStore (out : List Z) : Store Z h:=⟨fun _=>0,out⟩
def zeros (k h : ℕ) : Fin h→Expr k:=fun _=>.literal 0

def invoke (c : Stmt Z h) (args : Fin h→Expr k) : Stmt Z (k+h+1) :=
  .seq (setup args) (.seq (Placement.rename (localBank k h) c) (setup (zeros k h)))

def overhead (h B W : ℕ):=setupBudget h B W+setupBudget h B 0

theorem invocation (c : Stmt Z h) (args : Fin h→Expr k) (p : Fin k→ℕ) (out : List Z) (t : Store Z h)
    (n B W : ℕ) (kernel : Does c (loadedStore p args out) n t)
    (parentBound : ∀i,p i≤B) (returns : ∀i,t.reg i≤B) (size : ∀i,(args i).offset≤W ∧ (args i).terms.length≤W) :
    ∃v,v≤overhead h B W+n ∧ Does (invoke c args) (pack p (emptyStore out)) v (pack p (emptyStore t.out)) := by
  obtain ⟨a,ha,A⟩:=setup_run p args (emptyStore out) B W parentBound (fun _=>Nat.zero_le _) size
  have call_:=local_run p kernel
  have all_zero (i : Fin h) : ((zeros k h) i).offset≤0 ∧ ((zeros k h) i).terms.length≤0:=⟨le_rfl,le_rfl⟩
  obtain ⟨b,hb,B_⟩:=setup_run p (zeros k h) t B 0 parentBound returns all_zero
  have zeroAtEnd : loadedStore p (zeros k h) t.out=emptyStore t.out:=by
    ext j
    · simp [loadedStore,zeros,Expr.literal,Expr.value,emptyStore]
    · rfl
  rw [zeroAtEnd] at B_
  refine ⟨_,?_,Does.seq A (Does.seq call_ B_)⟩
  unfold overhead;omega

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Call
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Call.invocation
