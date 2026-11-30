import Paper7.GlobalParitySourceAddress
import Paper7.AlgebraPermissionExposedVerdictArray

/-! The complete unweighted directed adjacency matrix, with its entire diagonal,
is emitted in ordinary row-major order by the physical source predicates. -/
namespace Paper7.GlobalParitySourceMatrix
open DefinitionalCNF PermissionDiagonalOrder GlobalParityHamiltonianGraph GlobalParityHamiltonianSource
open GlobalParityHamiltonianHard GlobalParitySourceLogic GlobalParitySourceLanes GlobalParitySourceArc GlobalParitySourceAddress
open scoped Classical
open PermissionExposedSourceLocation WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter NativeBinary
def size_ (X M H:Term d):=(limit X M).plus (H.times (.constant 3))
def count (X M H:Term d):=let s:=size_ X M H;s.times s
def dim (F:CNF (Fin n)):=N n F.length (total F)
def bit (F:CNF (Fin n)) (j:Fin (dim F*dim F)):Bool:=
  let z:Fin (dim F)×Fin (dim F):=finProdFinEquiv.symm j;host (table F) z.1 z.2
def bytes (F:CNF (Fin n)):=List.ofFn (bit F)
theorem size_value (X M H:Term d) (v:Fin d→ℕ):(size_ X M H).eval v=N (X.eval v) (M.eval v) (H.eval v):=by
  simp only [size_,limit,N,Term.plus,Term.eval,Bin.eval,Term.times_value]
def r (d:ℕ):Term (d+2):=(index (k:=d)).up
def flat (X M H e:Term d):Query d:=
  let s:=size_ X M H
  .ex s (.ex s.up (.and (eq_ e.up.up (index.plus (s.up.up.times (r d))))
    (matrix X.up.up M.up.up H.up.up (r d) index)))
theorem unpack (F:CNF (Fin n)) (X M H e:Term d) (v:Fin d→ℕ) (nn:X.eval v=n) (mm:M.eval v=F.length)
    (hh:H.eval v=total F) (j:Fin (dim F*dim F)) (ord_:e.eval v=j.val):
    (flat X M H e).holds F v↔bit F j=true:=by
  let s:=size_ X M H
  have dim_:s.eval v=dim F:=by rw [size_value,nn,mm,hh];rfl
  let env:=fun i k=>extend (extend v i) k
  have row (i k:ℕ):(r d).eval (env i k)=i:=by rw [r,Term.lifted,index_value]
  have lv (t:Term d) (i k:ℕ):t.up.up.eval (env i k)=t.eval v:=by rw [Term.lifted,Term.lifted]
  have col (i k:ℕ):index.eval (env i k)=k:=index_value ..
  have address (i k:ℕ):(eq_ e.up.up (index.plus (s.up.up.times (r d)))).holds F (env i k)↔j.val=k+dim F*i:=by
    change e.up.up.eval _=index.eval _+(s.up.up.times (r d)).eval _ ↔ _
    rw [lv,col,Term.times_value,lv,row,dim_,ord_]
  have edge (i k:Fin (dim F)):(matrix X.up.up M.up.up H.up.up (r d) index).holds F (env i.val k.val)↔host (table F) i k=true:=
    read_ F _ _ _ _ _ _ ((lv ..).trans nn) ((lv ..).trans mm) ((lv ..).trans hh) i k (row ..) (col ..)
  change (∃i<s.eval v,∃k<s.up.eval (extend v i),(eq_ _ _).holds F (env i k) ∧ (matrix _ _ _ _ _).holds F (env i k))↔_
  simp only [Term.lifted,dim_]
  constructor
  · rintro ⟨i,hi,k,hk,coord,yes⟩;let a:Fin (dim F):=⟨i,hi⟩;let b:Fin (dim F):=⟨k,hk⟩
    have eq:finProdFinEquiv (a,b)=j:=Fin.ext ((address i k).mp coord).symm
    rw [bit,←eq,Equiv.symm_apply_apply];exact (edge a b).mp yes
  · intro yes;let z:Fin (dim F)×Fin (dim F):=finProdFinEquiv.symm j
    refine ⟨z.1.val,z.1.isLt,z.2.val,z.2.isLt,?_,(edge z.1 z.2).mpr yes⟩
    exact (address _ _).mpr (congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)).symm

def program (a:Layout d) (H:Term d):Family d:=.each (count a.vars a.rows_ H)
  ((flat a.vars.up a.rows_.up H.up index).code a.up (PermissionExposedVerdictArray.nth a.end_))
theorem emitted (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (a:Layout d) (H:Term d) (v:Fin d→ℕ)
    (m:ℤ→Bool) (pre:Ready F a v m) (hh:H.eval v=total F):
    let ns:=(count a.vars a.rows_ H).eval v;let out:=rows 0 m ((program a H).rows v)
    ns=(bytes F).length ∧ view out (a.end_.eval v) ns=bytes F:=by
  let K:=dim F*dim F;let C:=count a.vars a.rows_ H;let base:=a.end_.eval v
  have cv:C.eval v=K:=by dsimp only [C,count];rw [Term.times_value,size_value,pre.vars,pre.rows_,hh];rfl
  let f:ℕ→Bool:=fun i=>if h:i<K then bit F ⟨i,h⟩ else false
  let query:=flat a.vars.up a.rows_.up H.up index;let b:=PermissionExposedVerdictArray.nth a.end_
  have correct (i:ℕ) (hi:i<C.eval v):
      CircuitLanguages.Preparation.ResidueVerdict.Works base (query.code a.up b) b (extend v i) m (f i):=by
    let j:Fin K:=⟨i,hi.trans_eq cv⟩;let mem:=extend v i
    have after_:a.up.end_.eval mem≤b.eval mem:=by rw [PermissionExposedVerdictArray.nth_value];change a.end_.up.eval _≤_;rw [Term.lifted];omega
    have check:=query.computed F three a.up b mem m (lift pre i) after_
    have read_:query.holds F mem↔bit F j=true:=
      unpack F _ _ _ _ mem ((Term.lifted ..).trans pre.vars) ((Term.lifted ..).trans pre.rows_) ((Term.lifted ..).trans hh) j (index_value ..)
    have eq:decide (query.holds F mem)=f i:=by
      rw [show f i=bit F j from dif_pos j.isLt];apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq];exact read_
    rw [eq] at check;simpa only [Layout.up,mem,Term.lifted,base] using check
  have z:=PermissionExposedVerdictArray.computed base C a.end_ (query.code a.up b) v m f le_rfl correct m (fun _ _=>rfl)
  refine ⟨cv.trans (List.length_ofFn.symm),?_⟩
  rw [cv,view_ofFn,bytes,List.ofFn_inj];funext i
  exact (z.1 i.val (i.isLt.trans_eq cv.symm)).trans (dif_pos i.isLt)
#print axioms emitted
end Paper7.GlobalParitySourceMatrix
