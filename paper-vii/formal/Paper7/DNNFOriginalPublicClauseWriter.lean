import Paper7.DNNFOriginalPublicClauseRegisters
import Paper7.WordMultiTapeTemplateRecords
import Paper7.WordMultiTapeParentCalls

/-! Both data-dependent clause printers operate on the same permanent
register bank. The seven parameters are actual head positions. Their
workspace is disjoint and returns to zero after every invocation. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call Emitter LocalTables

def family : Bool→Family 7 | false=>warmup | true=>checkRow
def printer (which : Bool):=(family which).recordPrinter
def scratchSize:=max (printer false).scratch (printer true).scratch
def bankSize:=12+scratchSize+1

theorem fits_work (w : Bool) : (printer w).scratch≤scratchSize:=by
  cases w with | false=>exact Nat.le_max_left .. | true=>exact Nat.le_max_right ..

def bank (q : Scalars) (os : List RecordSource.Sym) : Store RecordSource.Sym bankSize:=
  pack (vals q) (emptyStore (h:=scratchSize) os)
def outer (c : Stmt RecordSource.Sym 12) : Stmt RecordSource.Sym bankSize:=Stmt.Placement.rename (parentBank 12 scratchSize) c
def arguments (i : Fin 7) : Fin bankSize:=parent scratchSize (Fin.castLE (show 7≤12 by decide) i)
def space (w : Bool) : Space bankSize (printer w).scratch:=⟨12,by
  change 12+(printer w).scratch≤12+scratchSize+1;have:=fits_work w;omega⟩
set_option maxRecDepth 4096 in
theorem arg_val (i : Fin 7) : (arguments i).val=i.val:=rfl
theorem space_first (w : Bool) : (space w).first=12:=rfl
def writer (w : Bool):=(printer w).stmt arguments (space w)
def parameters (q : Scalars):=regs q.start q.length q.raw q.digits q.width q.bags q.masks

theorem printed_args (q : Scalars) (os : List RecordSource.Sym) : (bank q os).reg ∘ arguments=parameters q:=by
  funext i;change (pack (vals q) (emptyStore (h:=scratchSize) os)).reg (parent scratchSize _)=_
  rw [at_parent];fin_cases i <;> rfl

theorem emit_family (which : Bool) (q : Scalars) (os : List RecordSource.Sym) (N : ℕ) (lim : ∀i,parameters q i≤N) :
    ∃u,u≤(printer which).fee.eval N ∧ Does (writer which) (bank q os) u
      (bank q (os++Compare.file ((family which).rows (parameters q)))):=by
  have pre : Before arguments (space which):=by
    intro i;rw [arg_val,space_first];exact Nat.lt_trans i.isLt (by decide : 7 < 12)
  have clean : Clear (bank q os) (space which):=by
    intro i
    let j:Fin scratchSize:=⟨i.val,i.isLt.trans_le (fits_work which)⟩
    change (pack (vals q) (emptyStore (h:=scratchSize) os)).reg (child 12 j)=0
    rw [at_child];rfl
  have bounded : Limited (bank q os) arguments N:=by
    intro i;change (((bank q os).reg ∘ arguments) i)≤N;rw [printed_args];exact lim i
  obtain ⟨u,hu,h⟩:=(printer which).run arguments (space which) (bank q os) N pre clean bounded
  rw [printed_args] at h
  have eq : (printer which).text (parameters q)=Compare.file ((family which).rows (parameters q)):=(family which).record_file _
  rw [eq] at h
  exact ⟨u,hu,h⟩

theorem outer_exec {c : Stmt RecordSource.Sym 12} {s t : Scalars} {xs ys : List RecordSource.Sym}
    (exec : Does c (small s xs) n (small t ys)) : Does (outer c) (bank s xs) n (bank t ys):=parent_run scratchSize exec

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner.emit_family
