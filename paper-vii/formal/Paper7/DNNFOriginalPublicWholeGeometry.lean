import Paper7.DNNFOriginalPublicWholeReader

/-! All six controlling dimensions are terminal unary head positions
of the second bare-binary pass. The projected program never receives
an externally supplied exponent, bag count, or visible cardinality. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.HeaderReader
open WordSimulation WordSimulation.MultiTape CounterCode Stmt Call Fold
open BitStream OrdinarySource DefinitionalCNF SourceTape SourceTape.BagSource LocalScanner ClauseScan

set_option maxRecDepth 8192
def coreAt (i : Fin registerCount):Fin fullCount:=child 7 (child 48 (child 7 i))
def readKeys:Fin 6→Fin fullCount:=Fin.lastCases (parent stateCount (4:Fin 7)) (fun i=>coreAt (RawTableau.selected i))
def terminal (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) (w : ℕ) (bs : List Bool):Store RecordSource.Sym fullCount:=
  let a:=addressWidth (m+n)
  let av:=addressWidth m
  let seed:=Compare.file (Raw.seeds 0 bs)
  st 1 1 1 a av 0 (pack (seedDone bs).reg (st 1 1 1 a av 0 (⟨(terminalBank s F w).reg,seed⟩:Store _ _)))

theorem terminal_values (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) (w : ℕ) (bs : List Bool):
    (terminal (m:=m) (n:=n) s F w bs).reg ∘ readKeys=Emitter.extend (extracted s F w) (addressWidth m):=by
  funext i;refine Fin.lastCases ?_ (fun j=>?_) i
  · simp only [Function.comp_apply,readKeys,Fin.lastCases_last,Emitter.extend,terminal,st,at_parent];rfl
  · simp only [Function.comp_apply,readKeys,Fin.lastCases_castSucc,Emitter.extend,terminal,st,coreAt,at_child]
    exact congrFun (selected_heads s F w) j

def secondPrice (L a av w : ℕ):=nextCost L a w+30*a+4*av+3*w+4*L+40

set_option maxRecDepth 8192 in
theorem second_pass (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) (w : ℕ) (b : Bool):
    let a:=addressWidth (m+n);let av:=addressWidth m;let ys:=bitsOf s F;let bs:=ProjectionHeader.put ⟨m,n,w,b⟩ ys
    ∃u,u≤secondPrice ys.length a av w ∧ Pass secondCode (middle a av w bs ys) bs u (terminal (m:=m) (n:=n) s F w bs):=by
  let a:=addressWidth (m+n)
  let av:=addressWidth m
  let ys:=bitsOf s F
  let bs:=ProjectionHeader.put ⟨m,n,w,b⟩ ys
  let seed:=Compare.file (Raw.seeds 0 bs)
  obtain ⟨u,uc,gen⟩:=raw_generate s F w
  have quiet:=idle_pass gen seed
  have left_:=lift_pass (regs 1 1 1 a av 0) quiet
  have joined_:=lift_pass (seedDone bs).reg left_
  obtain ⟨q,qc,run_⟩:=canonical secondCore m n w b ys joined_
  change u≤nextCost ys.length a w at uc
  change q≤u+30*a+4*av+3*w+4*ys.length+40 at qc
  exact ⟨q,by change q≤secondPrice ys.length a av w;unfold secondPrice;omega,run_⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.HeaderReader
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.HeaderReader.second_pass
