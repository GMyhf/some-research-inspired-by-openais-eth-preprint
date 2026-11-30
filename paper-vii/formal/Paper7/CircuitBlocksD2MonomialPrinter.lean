import Paper7.CircuitBlocksD2MonomialWord
import Paper7.CircuitBlocksLocalScalarFamily
import Paper7.NativeFamilyCompose

namespace Paper7.CircuitBlocks.Boundary.Monomial
open NativeIntegerMonomial NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat PermissionBareRecordRelation

def exponentGuard (stride base pos:Term k):Rel (k+1):=
  .and (.pure_ (.eq pos.up (stride.up.times index))) (.read (base.up.plus index))
def plan (p ell e q base:Term k):Plan k:=
  times (Scalar.total p ell e) (put (.ex (q.up.minus (.constant 1)) (exponentGuard (p.up.times e.up) base.up index)))

theorem guard_ (stride base pos:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap r:ℕ):
    (exponentGuard stride base pos).holds (extend v r) m cap↔
      pos.eval v=stride.eval v*r ∧ base.eval v+r<cap ∧ m (base.eval v+r:ℕ)=true:=by
  simp only [exponentGuard,Rel.holds,Test.holds,Term.times_value,Term.plus,Term.eval,Bin.eval,Term.lifted,index_value]

theorem stream_tensor (p ell e q base:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ) (z:ℤ)
    (prime:(q.eval v).Prime) (room:base.eval v+(q.eval v-1)≤cap)
    (rows_:∀i<q.eval v-1,m (base.eval v+i:ℕ)=decide (0<residue (q.eval v) z ∧ i=exponent (q.eval v) z)):
    let T:=(Scalar.total p ell e).eval v
    text_ (T+1) m cap (plan p ell e q base) v=tensor (p.eval v) (ell.eval v) (e.eval v) (q.eval v) z:=by
  classical
  let N:=(Scalar.total p ell e).eval v;let Q:=q.eval v;let a:=exponent Q z
  have size:N=p.eval v*(ell.eval v*e.eval v):=by simp only [N,Scalar.total,Term.times_value]
  have qp:2≤Q:=prime.two_le
  dsimp only;rw [plan,repeat_ _ _ _ _ _ _ (Nat.le_succ _)]
  change (List.range N).flatMap _=_
  have same:(List.range N).flatMap (fun j=>text_ (N+1) m cap (put (.ex (q.up.minus (.constant 1)) (exponentGuard (p.up.times e.up) base.up index))) (extend v j))=
      (List.range N).flatMap (fun j=>[decide (0<residue Q z ∧ j=(p.eval v*e.eval v)*a)]):=by
    apply List.flatMap_congr;intro j _
    rw [one_];apply congrArg List.singleton
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff]
    change (∃r<q.up.eval (extend v j)-1,(exponentGuard (p.up.times e.up) base.up index).holds (extend (extend v j) r) m cap)↔_
    simp only [guard_,Term.lifted,Term.times_value,index_value]
    constructor
    · rintro ⟨r,small,equal_,_,bit⟩;rw [rows_ r small,decide_eq_true_eq] at bit
      exact ⟨bit.1,equal_.trans (congrArg (fun k=>p.eval v*e.eval v*k) bit.2)⟩
    · rintro ⟨pos,eq⟩
      have bound:a<Q-1:=by have ex:=exponent_bound Q prime z pos;change a≤Q-2 at ex;omega
      exact ⟨a,bound,eq,by change base.eval v+(Q-1)≤cap at room;omega,by rw [rows_ a bound];exact decide_eq_true ⟨pos,rfl⟩⟩
  rw [same,flatten_range,size];rfl

def params (p ell e q L:ℕ):Fin 5→ℕ:=![p,ell,e,q,L]
def extractArgs:Fin 2→Term 5:=![.var 3,.var 4]
def pre:Family 5:=Family.Window.place NativePrimeMonomial.routine extractArgs (.constant 0)
def address:Term 5:=Family.Window.term extractArgs NativePrimeMonomial.resultT
def cap:Term 5:=address.plus ((Term.var 3).minus (.constant 1))
def program:=plan ((.var 0):Term 5) (.var 1) (.var 2) (.var 3) address
def tick:Term 5:=(Scalar.total (.var 0) (.var 1) (.var 2)).plus (.constant 1)

theorem computed (p ell e q:ℕ) (prime:q.Prime) (negative:Bool) (bs:List Bool):
    let v:=params p ell e q bs.length;let m:=memory (negative::bs)
    text_ (tick.eval v) (rows 0 m (pre.rows v)) (cap.eval v) program v=tensor p ell e q (NativeJetInteger.integer negative bs):=by
  let v:=params p ell e q bs.length;let m:=memory (negative::bs)
  have pars:Family.Window.args extractArgs v=NativePrimeBinaryResidue.params q bs.length:=by funext i;fin_cases i <;>rfl
  have returned:=NativePrimeMonomial.evaluated q prime negative bs
  rw [view_ofFn] at returned
  apply stream_tensor (.var 0) (.var 1) (.var 2) (.var 3) address v _ _ _ prime le_rfl
  intro i hi
  rw [pre,NativeFamilyCompose.zero_rows,pars,address,Family.Window.term_value,pars]
  change i<q-1 at hi
  have at_:=congrArg (fun xs:List Bool=>xs[i]?) returned
  simpa only [NativePrimeMonomial.file,List.getElem?_ofFn,hi,dif_pos,Option.some.injEq] using at_

theorem source_file:∃D:Decider,∃a:Fin D.k,∃f:Input→Input,∃K d:ℕ,PrintsWithin D a f (fun n=>K*(n+1)^d) ∧
    ∀p ell e q:ℕ,q.Prime→∀negative:Bool,∀bs:List Bool,
      f (RawFamily.binarySource (by decide:5≤252) (params p ell e q bs.length) (negative::bs))=
        Fields.word (tensor p ell e q (NativeJetInteger.integer negative bs)):=by
  obtain ⟨D,a,f,K,d,run_,printed⟩:=physical (by decide:5≤252) pre program tick cap
  refine ⟨D,a,f,K,d,run_,?_⟩;intro p ell e q prime negative bs
  have data:=printed (params p ell e q bs.length) (negative::bs) (Nat.zero_lt_succ _)
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word (data.trans (computed p ell e q prime negative bs)))

end Paper7.CircuitBlocks.Boundary.Monomial
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.source_file

