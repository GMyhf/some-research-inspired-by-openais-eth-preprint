import Paper7.NativePrimeLogTable
import Paper7.NativePrimeResidueFile

namespace Paper7.NativePrimeMonomial
open NativePrimeLogarithm WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree
  PermissionExposedPackingFormula CircuitLanguages.Preparation.ResidueSlices

def logAddress (b q a e:Term d):Term d:=
  ((NativePrimePowerTable.logBase b q).plus (a.times (q.minus (.constant 1)))).plus e
def cell (b q res e:Term d):Formula d:=.any q
  (.binary (· && ·) (.bit (res.up.plus (index d)))
    (.bit (logAddress b.up q.up (index d) e.up)))

theorem cell_law (b q res e:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (dst r:ℕ)
    (rq:r<q.eval v) (eq_:e.eval v<q.eval v-1)
    (tableFit:(NativePrimePowerTable.logTop b q).eval v≤dst) (resFit:res.eval v+q.eval v≤dst)
    (values:∀a<q.eval v,m (res.eval v+a:ℕ)=decide (a=r))
    (logs:∀a<q.eval v,∀j<q.eval v-1,
      m ((NativePrimePowerTable.logBase b q).eval v+a*(q.eval v-1)+j:ℕ)=
        decide (0<a ∧ j=logarithm (q.eval v) (generator (q.eval v)) a)):
    Means (cell b q res e) v m dst (0<r ∧ e.eval v=logarithm (q.eval v) (generator (q.eval v)) r):=by
  have each_ (a:ℕ) (aq:a<q.eval v):
      Means (.binary (· && ·) (.bit (res.up.plus (index d)))
        (.bit (logAddress b.up q.up (index d) e.up))) (extend v a) m dst
        (a=r ∧ 0<a ∧ e.eval v=logarithm (q.eval v) (generator (q.eval v)) a):=by
    have av:(index d).eval (extend v a)=a:=by simp only [index,Term.eval,extend,Fin.lastCases_last]
    have ra:(res.up.plus (index d)).eval (extend v a)=res.eval v+a:=by
      change res.up.eval (extend v a)+(index d).eval (extend v a)=_;rw [Term.lifted,av]
    have la:(logAddress b.up q.up (index d) e.up).eval (extend v a)=
        (NativePrimePowerTable.logBase b q).eval v+a*(q.eval v-1)+e.eval v:=by
      simp only [logAddress,NativePrimePowerTable.logBase,NativePrimePowerTable.top,
        Term.plus,Term.minus,Term.eval,Bin.eval,Term.times_value,Term.lifted,av]
    have first:Means (.bit (res.up.plus (index d))) (extend v a) m dst (a=r):=by
      apply read_
      · rw [ra];omega
      · rw [ra,values a aq,decide_eq_true_eq]
    have second:Means (.bit (logAddress b.up q.up (index d) e.up)) (extend v a) m dst
        (0<a ∧ e.eval v=logarithm (q.eval v) (generator (q.eval v)) a):=by
      apply read_
      · rw [la]
        have lower:(NativePrimePowerTable.logBase b q).eval v+a*(q.eval v-1)+e.eval v<
            (NativePrimePowerTable.logBase b q).eval v+q.eval v*(q.eval v-1):=by
          have h:=Nat.mul_le_mul_right (q.eval v-1) aq
          rw [Nat.succ_mul] at h;omega
        apply lower.trans_le
        simpa only [NativePrimePowerTable.logTop,Term.plus,Term.minus,Term.eval,Bin.eval,Term.times_value] using tableFit
      · rw [la,logs a aq _ eq_,decide_eq_true_eq]
    exact both _ _ first second
  apply equal (any_ _ _ _ _ _ _ each_)
  constructor
  · rintro ⟨a,_,rfl,hit⟩;exact hit
  · intro hit;exact ⟨r,rq,rfl,hit⟩

def program (b q res out:Term d):Family d:=paint (q.minus (.constant 1)) out
  (cell b.up q.up res.up (index d))

theorem computed (b q res out:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (r:ℕ)
    (rq:r<q.eval v) (tableFit:(NativePrimePowerTable.logTop b q).eval v≤out.eval v)
    (resFit:res.eval v+q.eval v≤out.eval v)
    (values:∀a<q.eval v,m (res.eval v+a:ℕ)=decide (a=r))
    (logs:∀a<q.eval v,∀j<q.eval v-1,
      m ((NativePrimePowerTable.logBase b q).eval v+a*(q.eval v-1)+j:ℕ)=
        decide (0<a ∧ j=logarithm (q.eval v) (generator (q.eval v)) a)):
    let next:=rows 0 m ((program b q res out).rows v)
    (∀e<q.eval v-1,next (out.eval v+e:ℕ)=decide (0<r ∧ e=logarithm (q.eval v) (generator (q.eval v)) r)) ∧
      agree (out.eval v) next m:=by
  have test (e:ℕ) (he:e<q.eval v-1):
      Means (cell b.up q.up res.up (index d)) (extend v e) m (out.eval v)
        (0<r ∧ e=logarithm (q.eval v) (generator (q.eval v)) r):=by
    have top_:(NativePrimePowerTable.logTop b.up q.up).eval (extend v e)=
        (NativePrimePowerTable.logTop b q).eval v:=by
      simp only [NativePrimePowerTable.logTop,NativePrimePowerTable.logBase,NativePrimePowerTable.top,
        Term.plus,Term.minus,Term.eval,Bin.eval,Term.times_value,Term.lifted]
    have base_:(NativePrimePowerTable.logBase b.up q.up).eval (extend v e)=
        (NativePrimePowerTable.logBase b q).eval v:=by
      simp only [NativePrimePowerTable.logBase,NativePrimePowerTable.top,
        Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted]
    have law_:=cell_law b.up q.up res.up (index d) (extend v e) m (out.eval v) r
      (by rwa [Term.lifted]) (by simpa only [index,Term.eval,extend,Fin.lastCases_last,Term.lifted] using he)
      (by rwa [top_]) (by simpa only [Term.lifted] using resFit)
      (by simpa only [Term.lifted] using values)
      (by simpa only [base_,Term.lifted] using logs)
    simpa only [Term.lifted,index,Term.eval,extend,Fin.lastCases_last] using law_
  obtain ⟨bits,old⟩:=painted (q.minus (.constant 1)) out (cell b.up q.up res.up (index d)) v m
    (fun e he=>(test e he).1)
  refine ⟨?_,old⟩
  intro e he
  exact (bits ⟨e,he⟩).trans (Bool.eq_iff_iff.mpr ((test e he).2.trans (by simp)))

end Paper7.NativePrimeMonomial
#print axioms Paper7.NativePrimeMonomial.computed
