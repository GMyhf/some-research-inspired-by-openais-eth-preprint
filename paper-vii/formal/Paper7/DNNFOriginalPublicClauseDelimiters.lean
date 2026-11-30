import Paper7.DNNFOriginalPublicClauseDispatch

/-! At the genuine end of the tree and at each genuine end of a
clause, the scanner executes the entire numerical operand printer.
Its step bound also pays for power construction and clearing starts. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call Emitter LocalTables

def point (start len L a w B R pos leaf : ℕ) : Scalars:=⟨start,len,L,a,w,B,R,pos,leaf⟩
def emitted (which : Bool) (q : Scalars):=Compare.file ((family which).rows (parameters q))
theorem bounded_parameters {start len L a w B R pos leaf N : ℕ} (s : start≤N) (n : len≤N) (l : L≤N)
    (ax : a≤N) (sw : w≤N) (bag : B≤N) (masks : R≤N) :
    ∀i,parameters (point start len L a w B R pos leaf) i≤N:=by
  intro i;fin_cases i <;> first | exact s | exact n | exact l | exact ax | exact sw | exact bag | exact masks

theorem power_cost (w N : ℕ) (small : w≤N) (pow : 2^w≤N):powerFee w+9≤80*(N+1)*(N+1):=by
  have scale:=Nat.mul_le_mul (show 10*2^w+5≤10*N+5 from by omega) small
  unfold powerFee;ring_nf at scale ⊢;omega

theorem tree_end (q : Scalars) (os : List RecordSource.Sym) (N : ℕ) (none_ : q.masks=0) (outside : q.leaf=0)
    (hw : q.width≤N) (hr : 2^q.width≤N) (bounded : ∀i,parameters {q with masks:=2^q.width} i≤N) :
    let q':={q with masks:=2^q.width}
    Fold.Bounded generate (allowance N) (bank q os) [.token (.single false)]
      (bank (applyOps q' cursor) (os++emitted false q')):=by
  let q':={q with masks:=2^q.width}
  obtain ⟨u,hu,pow⟩:=power_run q os none_
  obtain ⟨v,hv,put⟩:=emit_family false q' os N bounded
  have step_:=outer_exec (batch_run cursor q' (os++emitted false q'))
  have body : Does onTree (bank q os) (u+(v+expense q' cursor)) (bank (applyOps q' cursor) (os++emitted false q')):=
    Does.seq (outer_exec pow) (Does.seq put step_)
  have run_ : Does (generate (.token (.single false))) (bank q os) (1+(1+(u+(v+expense q' cursor)))) (bank (applyOps q' cursor) (os++emitted false q')):=by
    change Does finishToken _ _ _
    exact Does.yes (by rw [pointer_value];exact none_) (Does.yes (by rw [pointer_value];exact outside) body)
  apply Fold.single_pass run_
  have total:=power_cost q.width N hw hr
  change 1+(1+(u+(v+3)))+1≤(printer false).fee.eval N+(printer true).fee.eval N+80*(N+1)*(N+1)
  omega

theorem clause_end (q : Scalars) (os : List RecordSource.Sym) (N : ℕ) (live : q.masks≠0) (inside_ : q.start≠0)
    (start_ : q.start≤N) (len_ : q.length≤N) (bounded : ∀i,parameters q i≤N) :
    Fold.Bounded generate (allowance N) (bank q os) [.token (.single false)]
      (bank (applyOps q clauseEnd) (os++emitted true q)):=by
  obtain ⟨u,hu,put⟩:=emit_family true q os N bounded
  have body : Does onClause (bank q os) (u+expense q clauseEnd) (bank (applyOps q clauseEnd) (os++emitted true q)):=
    Does.seq put (outer_exec (batch_run _ q _))
  have run_ : Does (generate (.token (.single false))) (bank q os) (1+(1+(u+expense q clauseEnd))) (bank (applyOps q clauseEnd) (os++emitted true q)):=by
    change Does finishToken _ _ _
    exact Does.no (by rw [pointer_value];exact live) (Does.no (by rw [pointer_value];exact inside_) body)
  apply Fold.single_pass run_
  have cheap : expense q clauseEnd+3≤7*N+16:=by
    simp only [clauseEnd,expense,Op.fee,Op.next,Key.read,Key.put];omega
  have room_ : 7*N+16≤80*(N+1)*(N+1):=by ring_nf;omega
  unfold allowance;omega

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner.tree_end
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner.clause_end
