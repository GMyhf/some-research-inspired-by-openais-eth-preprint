import Paper7.DegreeThreeExactModels
import Paper7.MainUniformSumDispatch
import Paper7.AlgebraBridgeOrdinaryGraphOps

/-! Ordinary writer for the public three-slot output format. A local
row packet consists of the three actual unary owner indices in order.
The writer computes every one-hot cell physically from these packets. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.ExactFile
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch PermissionBridgeOrdinary
open scoped BigOperators Classical

def triple (a b c:ℕ):Word:=pair (tally a) (pair (tally b) (tally c))
theorem triple_ {α:Type} {s:α→Word} {a b c:α→ℕ} (x:N s a) (y:N s b) (z:N s c):
    Computes s (fun i=>triple (a i) (b i) (c i)):=x.both (y.both z)

theorem pick {α:Type} {s:α→Word} (f:α→Fin 3→ℕ) (j:α→Fin 3)
    (src:Computes s (fun x=>triple (f x 0) (f x 1) (f x 2))) (index:N s (fun x=>(j x).val)):
    N s (fun x=>f x (j x)):=by
  have h:=Loops.choose (equals index (const s 0)) src.first
    (Loops.choose (equals index (const s 1)) src.second.first src.second.second)
  apply h.congr;intro x;dsimp only;generalize j x=k;fin_cases k <;>norm_num;rfl

variable {α:Type} {s:α→Word} {n m:α→ℕ} (t:∀x,ExactTable (n x) (m x))
def pack (x:α) (c:Fin (m x)):Word:=triple ((t x).owner c 0).val ((t x).owner c 1).val ((t x).owner c 2).val

theorem print_ (varNum:N s n) (count:N s m) (pos:∀x,0<n x)
    (row:Computes (key s (n:=m)) (fun z=>pack t z.1 z.2)):Computes s (fun x=>(t x).raw):=by
  let size_:=fun x=>m x*3*n x
  let X:=Item size_
  let u:=key s (n:=size_)
  let p:=fun z:X=>finProdFinEquiv.symm z.2
  let q:=fun z:X=>finProdFinEquiv.symm (p z).1
  let v:=fun z:X=>(p z).2
  let c:=fun z:X=>(q z).1
  let j:=fun z:X=>(q z).2
  let r:=fun z:X=>(⟨z.1,c z⟩:Item m)
  have original_:Computes u (s∘Sigma.fst):=SumDispatch.source s size_
  have cap:N u (fun z:X=>n z.1):=original_.then_ (varNum.reindex Sigma.fst)
  have ix:N u (fun z:X=>z.2.val):=ordinal s size_
  have line:N u (fun z:X=>(p z).1.val):=quot ix cap (fun z=>pos z.1)
  have column:N u (fun z:X=>(v z).val):=rem_ ix cap (fun z=>pos z.1)
  have rowNum:N u (fun z:X=>(c z).val):=quot line (const u 3) (fun _=>by decide)
  have slot:N u (fun z:X=>(j z).val):=rem_ line (const u 3) (fun _=>by decide)
  have chosen:Computes u (fun z:X=>pack t z.1 (c z)):=(original_.both rowNum).then_ (row.reindex r)
  have address:=pick (fun z:X=>fun k=>((t z.1).owner (c z) k).val) j chosen slot
  have eq:=equals address column
  have bit:Computes u (fun z:X=>[(t z.1).cells z.2]):=by
    apply eq.congr;intro z;simp only [ExactTable.cells,Fin.val_inj,p,q,v,c,j]
  exact varNum.both (count.both (table_write s size_ (fun x=>(t x).cells) (mul (mul count (const s 3)) varNum) bit))

end Paper7.DegreeThreeHamiltonian.ExactFile
#print axioms Paper7.DegreeThreeHamiltonian.ExactFile.print_
