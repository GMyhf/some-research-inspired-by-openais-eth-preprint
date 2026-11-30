import Paper7.MainUniformSparseRaw
import Paper7.MainUniformSparseTerminalFile

/-! All leaves are realized at one physical size. Their exact truncated
expressions are added before the scalar-address lowering, so each leaf's
reverse Hermite convolution retains one consistent coordinate and all
cross-leaf predecessors use the same gate-address space. -/
noncomputable section
namespace Paper7.MainUniform.SparseJet
open MainSparse SparseRaw SparseTerminal ScheduledLeaf MarkedIncidence Postfix JetCompilation JetTerms Polynomial
open NativeDfsControl NativeDfsControl.Files Numbers WorkTape
open scoped Polynomial BigOperators
structure Indexed (V m:ℕ) where
  F : ℕ
  I : ℕ
  var : Fin I→Fin V
  fac : Fin I→Fin F
  sign : Fin I→Bool
  pin : Fin V→Bool→Option (Fin m)
  occurrences : ∀v,Fintype.card {i:Fin I//var i=v}≤3
  clauses : ∀f,Fintype.card {i:Fin I//fac i=f}≤3
  covered : V≤I
def Indexed.formula {v m:ℕ} (a:Indexed v m):Formula:=⟨v,a.F,a.I,m,a.var,a.fac,a.sign,a.pin,a.occurrences,a.clauses,a.covered⟩
def index (p:Formula) {v m:ℕ} (hv:p.V=v) (hm:p.m=m):Indexed v m:=
  let a:Indexed p.V p.m:=⟨p.F,p.I,p.var,p.fac,p.sign,p.pin,p.var_degree,p.clauses,p.cover⟩
  hv ▸ hm ▸ a
theorem index_eq (p:Formula) {v m:ℕ} (hv:p.V=v) (hm:p.m=m):(index p hv hm).formula=p:=by cases hv;cases hm;cases p;rfl

def N (p:Original k):ℕ:=SparseTerminal.Leaf.physicalSize k p.n p.rows
structure Job (k:ℕ) extends Original k where
  k2 : 2≤k
  ready : Ready (N toOriginal)
namespace Job
def leaf (p:Job k) (i:Fin p.count):SparseTerminal.Leaf k:=p.toOriginal.leaf p.k2 i
def indexed (p:Job k) (i:Fin p.count):Indexed (N p.toOriginal) (p.n*2):=
  index (p.leaf i).cnf.physical ((p.leaf i).size_eq) rfl
def large (p:Job k) (i:Fin p.count):Large:=⟨(p.indexed i).formula,p.ready⟩
theorem underlying (p:Job k) (i:Fin p.count):(p.large i).toFormula=(p.leaf i).cnf.physical:=index_eq .. 
def q (p:Job k):ℕ:=(schedule (N p.toOriginal)).q
def Q (p:Job k):ℕ:=(schedule (N p.toOriginal)).Q
def J (p:Job k):ℕ:=p.q+1
def W (p:Job k):ℕ:=Walk.precision p.Q+HermiteEmitter.outputWidth p.Q p.J p.Q*p.J
def one (p:Job k) (i:Fin p.count):Term p.J:=(p.large i).leaf.term_
def term_ (p:Job k):Term p.J:=Term.folded false (scalar p.J p.W 0) (List.ofFn p.one)
def B (p:Job k):ℕ:=Nat.clog 2 (p.n*2+p.term_.count*stride p.J+1)
theorem width (p:Job k):2≤p.W:=(p.large ⟨0,p.count_pos⟩).leaf.wide
theorem room (p:Job k):p.n*2+p.term_.count*stride p.J+1≤2^p.B:=Nat.le_pow_clog (by decide) _
theorem valid_at (p:MarkedIncidence.Source) (b:ℕ) (pr:p.m≤2^b):valid b p.W p.m p.term_:=by
  have ports (v:Fin p.c.V) (t:Bool):LeafOK b p.W p.m (p.d.marker v t):=MarkedIncidence.good p.W b _ p.wide pr
  apply fold_ok _ _ _ _ _ _ (scalar_ok _ _ _ p.wide 0)
  intro e he;obtain ⟨t,rfl⟩:=List.mem_ofFn.mp he
  exact ⟨(p.node t).valid_ b p.m ports,(p.reverse t).good b p.m⟩
theorem valid_ (p:Job k):valid p.B p.W (p.n*2) p.term_:=by
  apply fold_ok _ _ _ _ _ _ (scalar_ok _ _ _ p.width 0);intro e he
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp he
  apply valid_at (p.large i).leaf p.B
  change p.n*2≤2^p.B;have h:=p.room;omega
def task (p:Job k):Writer.Job:=⟨p.J,p.W,p.B,p.n*2,0,p.term_,p.width,by have h:=p.room;change (0+p.term_.count)*stride p.J≤_;rw [Nat.zero_add];omega,p.valid_⟩
def rows_ (p:Job k):List Dag.Row:=program p.W 0 p.term_
def output (p:Job k):Word:=p.task.output
theorem value {T:Type} [CommRing T] [Algebra ℚ T] (p:Job k) (w:ℕ→T) (i:Fin p.count):
    (meaning p.W w (p.one i)).coeff p.q=(p.leaf i).cnf.polynomial w:=by
  have e:=((p.large i).leaf.coefficient w (p.large i).degree_room).trans ((p.large i).value w)
  apply e.trans
  let f:=fun a:Formula=>markedSum a.var a.fac a.sign a.pin w
  exact (congrArg f (p.underlying i)).trans ((p.leaf i).cnf.costs w)
theorem coefficient {T:Type} [CommRing T] [Algebra ℚ T] (p:Job k) (w:ℕ→T):
    (meaning p.W w p.term_).coeff p.q=p.input.polynomial w:=by
  let i:Fin p.J:=⟨p.q,Nat.lt_succ_self _⟩
  have z:=scalar_eval (J:=p.J) p.W 0 w p.width (by decide) i
  change (meaning p.W w (scalar _ p.W 0)).coeff p.q=_ at z
  rw [term_,fold_add,List.map_ofFn,List.sum_ofFn,coeff_add,finset_sum_coeff,z]
  simp only [Int.cast_zero,map_zero,coeff_zero,zero_add,Function.comp_apply]
  rw [←p.toOriginal.sum p.k2 w,List.sum_ofFn];exact Finset.sum_congr rfl (fun j _=>p.value w j)
theorem last (p:Job k):reg p.J (0+p.term_.count-1) p.q+1=p.rows_.length:=by
  rw [rows_,program_length];obtain ⟨d,hd⟩:=Nat.exists_eq_succ_of_ne_zero p.term_.positive.ne'
  simp only [hd,J,reg,anchor,base,stride,line,Nat.succ_mul,Nat.zero_add,Nat.succ_sub_one,Nat.zero_mul];omega
def Correct (p:Job k):Prop:=Dag.readRows p.B p.W p.rows_.length p.task.body=some (p.rows_,[]) ∧ Dag.Checked p.B p.W (p.n*2) 0 p.rows_ ∧
  ∀(T:Type) [CommRing T] [Algebra ℚ T] (w bank:ℕ→T),Dag.run p.W w 0 p.rows_ bank (p.rows_.length-1)=p.input.polynomial w
theorem correct (p:Job k):p.Correct:=by
  have ok:Dag.Checked p.B p.W (p.n*2) 0 p.rows_:=by simpa only [base,Nat.zero_mul] using topology p.B p.W (p.n*2) 0 p.term_ p.valid_ p.width p.task.end_
  refine ⟨by simpa only [Writer.Job.body,List.append_nil] using Dag.parsed p.rows_ p.B p.W [] ok.fits,ok,?_⟩
  intro T _ _ w bank;let i:Fin p.J:=⟨p.q,Nat.lt_succ_self _⟩
  have ptr:p.rows_.length-1=reg p.J (0+p.term_.count-1) i.val:=by have h:=p.last;change _=reg _ _ p.q;omega
  rw [ptr,←p.coefficient w];simpa only [base,Nat.zero_mul] using execute p.W w bank 0 p.term_ i
end Job
end Paper7.MainUniform.SparseJet
#print axioms Paper7.MainUniform.SparseJet.Job.correct
