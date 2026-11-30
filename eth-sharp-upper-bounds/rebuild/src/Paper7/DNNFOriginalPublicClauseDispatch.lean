import Paper7.DNNFOriginalPublicClauseWriter
import Paper7.DNNFOriginalPublicClausePower

/-! A delimiter in the original bare file dispatches by two measured
head positions. Before the bitmap exists an open leaf marks a bag end.
Afterwards a positive saved clause start marks a clause end. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call Emitter

def cursor : List Op:=[.add .pos 1]
def bagEnd : List Op:=[.zero .leaf,.add .pos 1]
def clauseEnd : List Op:=[.zero .start,.zero .length,.add .pos 1]
def plain : Geometry.Token→List Op
  | .pair false=>[.add .pos 2]
  | .pair true=>[.add .bags 1,.add .leaf 1,.add .pos 2]
  | .word false=>[.copy .digits .pos (by decide),.add .pos 1]
  | .word true=>[.copy .digits .pos (by decide),.add .pos 2,.add .length 1]
  | .single true=>[.copy .pos .start (by decide),.add .start 2,.add .pos 1]
  | .single false=>cursor

def pointer (k : Key) :=parent scratchSize k.reg
def onTree:=Stmt.seq (outer power) (.seq (writer false) (outer (batch cursor)))
def onClause:=Stmt.seq (writer true) (outer (batch clauseEnd))
def finishToken : Stmt RecordSource.Sym bankSize:=.cond (pointer .masks)
  (.cond (pointer .leaf) onTree (outer (batch bagEnd)))
  (.cond (pointer .start) (outer (batch cursor)) onClause)
def token (t : Geometry.Token) : Stmt RecordSource.Sym bankSize:=
  if t=.single false then finishToken else outer (batch (plain t))
def generate : Scan.Item→Stmt RecordSource.Sym bankSize | .digit|.slot=>.skip | .token t=>token t

def limit (q : Scalars) (N : ℕ):=∀k : Key,k.read q≤N
def allowance (N : ℕ):=(printer false).fee.eval N+(printer true).fee.eval N+80*(N+1)*(N+1)

theorem pointer_value (k : Key) (q : Scalars) (os : List RecordSource.Sym) : (bank q os).reg (pointer k)=k.read q:=
  (at_parent (vals q) (emptyStore (h:=scratchSize) os) k.reg).trans (inspect_ q k)

theorem limit_params {q : Scalars} {N : ℕ} (h : limit q N) : ∀i,parameters q i≤N:=by
  intro i;fin_cases i <;> first | exact h .start | exact h .length | exact h .raw | exact h .digits | exact h .width | exact h .bags | exact h .masks

theorem regular (q : Scalars) (t : Geometry.Token) (normal : t≠.single false) (os : List RecordSource.Sym) :
    Does (generate (.token t)) (bank q os) (expense q (plain t)) (bank (applyOps q (plain t)) os):=by
  change Does (token t) _ _ _;rw [token,if_neg normal];exact outer_exec (batch_run _ q os)

theorem regular_cost (q : Scalars) (t : Geometry.Token) (N : ℕ) (pos : q.pos≤N) (digits : q.digits≤N) :
    expense q (plain t)+1≤7*N+16:=by
  cases t with | single b|pair b|word b=>cases b <;> simp [plain,cursor,expense,Op.fee,Key.read] <;> omega

theorem room (N : ℕ) : 7*N+16≤allowance N:=by unfold allowance;ring_nf;omega

theorem regular_one (q : Scalars) (t : Geometry.Token) (normal : t≠.single false) (os : List RecordSource.Sym)
    (N : ℕ) (pos : q.pos≤N) (digits : q.digits≤N) : Fold.Bounded generate (allowance N) (bank q os)
      [.token t] (bank (applyOps q (plain t)) os):=
  Fold.single_pass (regular q t normal os) ((regular_cost q t N pos digits).trans (room N))

theorem settled (q : Scalars) (os : List RecordSource.Sym) (hasMask : q.masks≠0) (noClause : q.start=0) :
    Does (generate (.token (.single false))) (bank q os) (1+(1+expense q cursor)) (bank (applyOps q cursor) os):=by
  change Does finishToken _ _ _
  exact Does.no (by rw [pointer_value];exact hasMask)
    (Does.yes (by rw [pointer_value];exact noClause) (outer_exec (batch_run _ q os)))

theorem closed_bag (q : Scalars) (os : List RecordSource.Sym) (noMask : q.masks=0) (inside_ : q.leaf≠0) :
    Does (generate (.token (.single false))) (bank q os) (1+(1+expense q bagEnd)) (bank (applyOps q bagEnd) os):=by
  change Does finishToken _ _ _
  exact Does.yes (by rw [pointer_value];exact noMask)
    (Does.no (by rw [pointer_value];exact inside_) (outer_exec (batch_run _ q os)))

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner.closed_bag
