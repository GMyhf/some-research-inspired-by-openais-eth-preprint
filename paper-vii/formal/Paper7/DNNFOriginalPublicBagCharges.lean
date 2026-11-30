import Paper7.DNNFOriginalPublicBagParsing

/-! A polynomial uniform bound for each physical scanner token,
including all per-bag row emission, parameter copies and cleanup. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call BagScan

def budget (B : ℕ):=overhead 33 B 1+1000000*(4*B+1)^5+returnWork B B B B+7*B+30

theorem cushion (B : ℕ) : 7*B+30≤budget B:=by unfold budget;omega
theorem cleanup_bound (a w q x B : ℕ) (h₁ : a≤B) (h₂ : w≤B) (h₃ : q≤B) (h₄ : x≤B) : returnWork a w q x≤returnWork B B B B:=by
  unfold returnWork productTime;gcongr

theorem closing (pos base a w q x B : ℕ) (out : List RecordSource.Sym) (fields : location x a q≤base)
    (hp : pos≤B) (ha : a≤B) (hw : w≤B) (hq : q≤B) (room : next base a w≤B) :
    Fold.Bounded generate (budget B) (bank pos base a w q x 1 out) [.token (.single false)]
      (bank (pos+1) (next base a w) a w 0 0 0 (out++Compare.file (localRows base a w ⟨x,q⟩))) := by
  let os:=out++Compare.file (localRows base a w ⟨x,q⟩)
  have baseFit : base≤B:=(Nat.le_add_right _ _).trans room
  have xfit : x≤B:=((Nat.le_add_right _ _).trans fields).trans baseFit
  obtain ⟨u,hu,called⟩:=invocation pos base a w q x B out fields hp ha hw hq room
  have emit:=Hardware.emission_bound base a w q
  have poly : (base+a+w+q+1)^5≤(4*B+1)^5:=by gcongr;omega
  have cap:=emit.trans (Nat.mul_le_mul_left 1000000 poly)
  have cleared:=cleanup_bound a w q x B ha hw hq xfit
  have loop_:=Does.seq called (parent_run 33 (returned pos base a w q x os))
  have flag : (bank pos base a w q x 1 out).reg (parent 33 (6:Fin 9))=1:=at_parent .. 
  have actual : Does (generate (.token (.single false))) _ (1+(u+returnWork a w q x)) _:=Does.no (by rw [flag];decide) loop_
  exact Fold.single_pass actual (by unfold budget;omega)

theorem opened_bound (pos base a w B : ℕ) (out : List RecordSource.Sym) (fit : pos≤B) :
    Fold.Bounded generate (budget B) (bank pos base a w 0 0 0 out) [.token (.pair true)]
      (bank (pos+2) base a w 0 (pos+3) 1 out) := by
  exact Fold.single_pass (opened pos base a w out) (by have :=cushion B;omega)

theorem name_bound (pos base a w q x B : ℕ) (out : List RecordSource.Sym) (fit : a≤B) :
    Fold.Bounded generate (budget B) (bank pos base a w q x 1 out) [.token (.word false)]
      (bank (pos+(a+1)) base a w (q+1) x 1 out) := by
  exact Fold.single_pass (name pos base a w q x out) (by have :=cushion B;omega)

inductive Plain : Geometry.Token→Prop where
  | single (b : Bool) : Plain (.single b)
  | branch : Plain (.pair false)
  | literal : Plain (.word true)

theorem plain (z : Geometry.Token) (legal : Plain z) (pos base a w B : ℕ) (out : List RecordSource.Sym) (fit : a≤B) :
    Fold.Bounded generate (budget B) (bank pos base a w 0 0 0 out) [.token z] (bank (pos+part a z) base a w 0 0 0 out):=by
  have limit:=cushion B
  cases legal with
  | single d=>
    cases d with
    | false=>exact Fold.single_pass (outside pos base a w out) (by omega)
    | true=>exact Fold.single_pass (parent_run 33 (progressed pos base a w 0 0 0 out (.single true))) (by change 1+1≤budget B;omega)
  | branch=>exact Fold.single_pass (parent_run 33 (progressed pos base a w 0 0 0 out (.pair false))) (by change 3+1≤budget B;omega)
  | literal=>exact Fold.single_pass (parent_run 33 (progressed pos base a w 0 0 0 out (.word true))) (by change 7*a+2+(2+1)+1≤budget B;omega)

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan.closing
