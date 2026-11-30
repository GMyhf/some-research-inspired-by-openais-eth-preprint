import Paper7.DNNFOriginalPublicPayloadCounter

/-! One fixed loop prints every digit kernel for arbitrary input width;
source positions advance by one and the scratch workspaces advance by
the fixed verified kernel stride. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Writer
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode
open Stmt

def generate : Stmt RecordSource.Sym 8:=.loop 5 digit
def cost (b a : ℕ):=(1+job (arena b a))*a+1

theorem loop (x y best extra b a : ℕ) (out : List RecordSource.Sym) (hx : x+a≤b)
    (hy : y+a≤b) (be : best≤b) (ex : extra≤b) :
    ∃t,t≤cost b a ∧ Does generate (active x y best extra b a out) t
      (active (x+a) (y+a) best extra (arena b a) 0 (out++Compare.file (payloadRows x y best extra b a))) := by
  let prefix_:=fun i=>out++Compare.file (payloadRows x y best extra b i)
  let path:=fun j=>active (x+(a-j)) (y+(a-j)) best extra (arena b (a-j)) j (prefix_ (a-j))
  have descend (j : ℕ) (hj : j<a) : ∃u,u≤job (arena b a) ∧ Does digit (path (j+1)) u (path j):=by
    let n:=a-(j+1)
    have less : n≤a:=by dsimp [n];omega
    have nxt : n+1=a-j:=by dsimp [n];omega
    have inRange:=Nat.mul_le_mul_right stride less
    let S:=active (x+n) (y+n) best extra (arena b n) (j+1) (prefix_ n)
    have all (i : Fin 8) : S.reg i≤arena b a:=by
      fin_cases i <;> simp [S,active,arena] <;> omega
    obtain ⟨u,hu,step⟩:=emitted (x+n) (y+n) best extra (arena b n) j (arena b a) (prefix_ n) all
    have pos : arena b n+stride=arena b (a-j):=by rw [←nxt];simp [arena,Nat.succ_mul,Nat.add_assoc]
    have single_ : image (x+n) (y+n) best extra (arena b n)=Flat.Relative.instantiated payload (digitKeys x y best extra n) (arena b n):=by
      unfold image digitKeys;simp
    have fileEq : prefix_ n++Compare.file (image (x+n) (y+n) best extra (arena b n))=prefix_ (a-j):=by
      rw [←nxt,single_];simp [prefix_,payloadRows,Compare.add_file,List.append_assoc]
    have xx : x+n+1=x+(a-j):=by omega
    have yy : y+n+1=y+(a-j):=by omega
    rw [xx,yy,pos,fileEq] at step
    exact ⟨u,hu,step⟩
  obtain ⟨t,cap,res⟩:=bounded_countdown 5 digit path a (job (arena b a)) (fun j _=>rfl) descend
  have base : path a=active x y best extra b a out:=by simp [path,arena,prefix_,payloadRows,Compare.file,RecordSource.file]
  have last : path 0=active (x+a) (y+a) best extra (arena b a) 0 (prefix_ a):=by simp [path]
  rw [base,last] at res
  exact ⟨t,cap,res⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Writer
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Writer.loop
