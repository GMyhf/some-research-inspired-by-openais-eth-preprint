import Paper7.QuadraticVerifierPhysicalPolicyCompile

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open SharedCircuit TruthCNF CircuitEncoding NativeBinary CircuitLanguages CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def Saved (p : Program (Gate (Fin w)) g) (o : Fin g) (m : ℤ→Bool):Prop:=
  let n:=(bare p o).prefix_
  textAt m (n+1) ((n+1)*n)=(marked p o).spelling
def test (N W G B : Term k):Family k:=
  let tag:=guardAt N
  .seq (check N W G (.constant 0) B tag) (NativeFamilyGuard.template (run N W G B) tag)

theorem one (N W G B : Term k) (v : Fin k→ℕ) (p : Program (Gate (Fin w)) g) (o : Fin g) (len:N.eval v=(bare p o).prefix_):
    Transfer (test N W G B) v (bare p o).Original (Saved p o) ((bare p o).Named (W.eval v) (G.eval v) 0 (B.eval v)):=by
  intro m raw;let s:=bare p o;let tag:=guardAt N;let F:=run N W G B
  let checked:=rows 0 m ((check N W G (.constant 0) B tag).rows v);let plain:=rows 0 checked (F.rows v)
  let next_:=rows 0 checked ((NativeFamilyGuard.template F tag).rows v)
  obtain ⟨save_,slots_,guard_,_⟩:=common_values N v;have sz:N.eval v=s.prefix_:=len
  have small:s.prefix_≤tag.eval v:=by change s.prefix_≤(guardAt N).eval v;omega
  have all_:s.prefix_+1+2*((s.prefix_+1)*s.prefix_)≤tag.eval v:=by change _≤(guardAt N).eval v;rw [guard_,save_,slots_,sz]
  have checked_:=testing N W G (.constant 0) B tag v m s sz (sz ▸ small) (original_headers s m raw)
  have same:s.Original checked:=fun i hi=>(checked_.2 i (hi.trans_le small)).trans (raw i hi)
  have step (j : ℕ) (hj:j<tag.eval v):next_ j=if checked (tag.eval v) then plain j else checked j:=by
    apply NativeFamilyGuard.executed
    change j<(NativeFamilyBounds.feeTerm _ _).eval v+(tag.eval v+1);omega
  change s.Original (rows 0 m ((test N W G B).rows v)) ∧ (Saved p o m ∨ s.Named (W.eval v) (G.eval v) 0 (B.eval v)→Saved p o (rows 0 m ((test N W G B).rows v)))
  simp only [test,Family.rows,rows_append]
  by_cases yes:checked (tag.eval v)=true
  · obtain ⟨val,keep⟩:=run_result N W G B v checked p o len (checked_.1.mp yes) same
    have eq:agree (tag.eval v) next_ plain:=fun i hi=>by simpa only [yes,if_true] using step i hi
    have output:Saved p o plain:=by simpa only [Saved,save_,slots_,len] using val
    exact ⟨fun i hi=>(eq _ (hi.trans_le small)).trans ((keep _ (hi.trans_eq len.symm)).trans (same _ hi)),fun _=>(same_text plain next_ _ _ _ all_ eq).trans output⟩
  · have eq:agree (tag.eval v) next_ m:=fun i hi=>(by simpa only [yes,if_false] using step i hi : next_ i=checked i).trans (checked_.2 i hi)
    exact ⟨fun i hi=>(eq _ (hi.trans_le small)).trans (raw i hi),fun h=>by
      rcases h with val|new_
      · exact (same_text m next_ _ _ _ all_ eq).trans val
      · exact (yes (checked_.1.mpr new_)).elim⟩

def tryWidths (N W G : Term k):Family k:=.each (plus1 N) (test N.up W.up G.up (last k))
def tryGates (N W : Term k):Family k:=.each (plus1 N) (tryWidths N.up W.up (last k))
def scan (N : Term k):Family k:=.each (plus1 N) (tryGates N.up (last k))

theorem widths (N W G : Term k) (v : Fin k→ℕ) (p : Program (Gate (Fin w)) g) (o : Fin g) (sz:N.eval v=(bare p o).prefix_):
    Transfer (tryWidths N W G) v (bare p o).Original (Saved p o) (∃b<N.eval v+1,(bare p o).Named (W.eval v) (G.eval v) 0 b):=by
  apply search_loop;intro b _
  simpa only [Term.lifted,last_value] using one N.up W.up G.up (last k) (CounterCode.Stmt.Emitter.extend v b) p o ((Term.lifted ..).trans sz)
theorem gates (N W : Term k) (v : Fin k→ℕ) (p : Program (Gate (Fin w)) g) (o : Fin g) (sz:N.eval v=(bare p o).prefix_):
    Transfer (tryGates N W) v (bare p o).Original (Saved p o) (∃h<N.eval v+1,∃b<N.eval v+1,(bare p o).Named (W.eval v) h 0 b):=by
  apply search_loop;intro h _
  simpa only [Term.lifted,last_value] using widths N.up W.up (last k) (CounterCode.Stmt.Emitter.extend v h) p o ((Term.lifted ..).trans sz)
theorem selected (N : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (p : Program (Gate (Fin w)) g) (o : Fin g)
    (sz:N.eval v=(bare p o).prefix_) (raw:(bare p o).Original m):Saved p o (rows 0 m ((scan N).rows v)):=by
  let s:=bare p o
  have overall:=search_loop (plus1 N) (tryGates N.up (last k)) v s.Original (Saved p o)
    (fun i=>∃h<N.eval v+1,∃b<N.eval v+1,s.Named i h 0 b) (by
      intro i _;simpa only [Term.lifted,last_value] using gates N.up (last k) (CounterCode.Stmt.Emitter.extend v i) p o ((Term.lifted ..).trans sz))
  obtain ⟨bit,gfit⟩:=width_bound s
  have n:=listed_length s;change (bare p o).prefix_=w+1+s.spelling.length at n
  have t:0=SelectedIndex.count s.cut:=(empty g).symm
  exact (overall m raw).2 (Or.inr ⟨w,by change w<N.eval v+1;omega,g,by omega,Code.width w g,by omega,rfl,rfl,t,rfl⟩)

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy.selected

