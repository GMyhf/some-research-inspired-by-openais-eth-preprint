import Paper7.NativePrimePowerTable
import Paper7.NativePrimeFirstSearch
import Paper7.CircuitLanguageResidueSlices

namespace Paper7.NativePrimePowerTable
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree
  PermissionExposedPackingFormula NativePrimeLogarithm
open CircuitLanguages.Preparation.ResidueSlices

def Table (a q:ℕ) (m:ℤ→Bool):Prop:=
  ∀t<q,∀g<q,∀x<q,m (site a q t g x)=decide (x=power q g t)

def hasPower (b q g a:Term d):Formula d:=.any (q.minus (.constant 1))
  (.bit (addr b.up q.up (index d) g.up a.up))

theorem has_law (b q g a:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (dst:ℕ)
    (gq:g.eval v<q.eval v) (aq:a.eval v<q.eval v)
    (cap:(top b q).eval v≤dst) (table:Table (b.eval v) (q.eval v) m):
    Means (hasPower b q g a) v m dst (∃e<q.eval v-1,power (q.eval v) (g.eval v) e=a.eval v):=by
  apply any_ _ _ _ _ _ _
  intro e he
  have eq:(addr b.up q.up (index d) g.up a.up).eval (extend v e)=
      site (b.eval v) (q.eval v) e (g.eval v) (a.eval v):=by
    rw [loc,Term.lifted,Term.lifted,Term.lifted,Term.lifted]
    simp only [index,Term.eval,extend,Fin.lastCases_last]
  have et:e<q.eval v:=by change e<q.eval v-1 at he;omega
  apply read_
  · rw [eq]
    have inside:=Cuboid.inside (b.eval v) (q.eval v) (q.eval v) (q.eval v) e (g.eval v) (a.eval v) et gq aq
    apply inside.trans_le
    simpa only [top,Term.plus,Term.eval,Bin.eval,Term.times_value] using cap
  · rw [eq,table e et _ gq _ aq,decide_eq_true_eq]
    exact eq_comm

def missing (b q g:Term d):Formula d:=.any (q.minus (.constant 1))
  (.same false (hasPower b.up q.up g.up ((index d).plus (.constant 1))))
def hit (b q g:Term d):Formula d:=.binary (· && ·)
  (PermissionBarePublicFormula.formula (PermissionBarePhysicalField.less (.constant 0) g))
  (.same false (missing b q g))

theorem hit_law (b q g:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (dst:ℕ)
    (gq:g.eval v<q.eval v) (cap:(top b q).eval v≤dst) (table:Table (b.eval v) (q.eval v) m):
    Means (hit b q g) v m dst (acceptable (q.eval v) (g.eval v)=true):=by
  have miss:Means (missing b q g) v m dst
      (∃a<q.eval v-1,¬∃e<q.eval v-1,power (q.eval v) (g.eval v) e=a+1):=by
    apply any_ _ _ _ _ _ _
    intro a ha
    apply negative
    have terms:(top b.up q.up).eval (extend v a)=(top b q).eval v:=by
      simp only [top,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted]
    have h:=has_law b.up q.up g.up ((index d).plus (.constant 1)) (extend v a) m dst
      (by rwa [Term.lifted,Term.lifted])
      (by simp only [Term.plus,Term.eval,Bin.eval,index,extend,Fin.lastCases_last,Term.lifted];change a<q.eval v-1 at ha;omega)
      (by rwa [terms]) (by simpa only [Term.lifted] using table)
    simpa only [Term.lifted,Term.plus,Term.eval,Bin.eval,index,extend,Fin.lastCases_last] using h
  have pos:Means (PermissionBarePublicFormula.formula (PermissionBarePhysicalField.less (.constant 0) g))
      v m dst (0<g.eval v):=equal (PermissionBarePublicFormula.meaning _ v m dst)
        (PermissionBarePhysicalField.less_ (.constant 0) g v)
  apply equal (both _ _ pos (negative _ miss))
  simp only [acceptable,Bool.and_eq_true,decide_eq_true_eq,covers,List.all_eq_true,List.mem_range,
    List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨positive,nomiss⟩
    refine ⟨positive,fun a ha=>?_⟩
    by_contra missing_
    exact nomiss ⟨a,ha,missing_⟩
  · rintro ⟨positive,all_⟩
    exact ⟨positive,fun ⟨a,ha,no⟩=>no (all_ a ha)⟩

def first (b q g:Term d):Formula d:=.binary (· && ·) (hit b q g)
  (.same false (.any g (hit b.up q.up (index d))))

theorem first_law (b q g:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (dst:ℕ)
    (prime:(q.eval v).Prime) (gq:g.eval v<q.eval v)
    (cap:(top b q).eval v≤dst) (table:Table (b.eval v) (q.eval v) m):
    Means (first b q g) v m dst (g.eval v=generator (q.eval v)):=by
  have old:Means (.any g (hit b.up q.up (index d))) v m dst
      (∃h<g.eval v,acceptable (q.eval v) h=true):=by
    apply any_ _ _ _ _ _ _
    intro h hh
    have hv:(index d).eval (extend v h)=h:=by simp only [index,Term.eval,extend,Fin.lastCases_last]
    have bv:(top b.up q.up).eval (extend v h)=(top b q).eval v:=by
      simp only [top,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted]
    have law_:=hit_law b.up q.up (index d) (extend v h) m dst
      (by rw [hv,Term.lifted];omega) (by rwa [bv]) (by simpa only [Term.lifted] using table)
    simpa only [Term.lifted,hv] using law_
  apply equal (both _ _ (hit_law b q g v m dst gq cap table) (negative _ old))
  apply Iff.trans ?_ (generator_first _ _ prime gq)
  simp only [not_exists,not_and,Bool.not_eq_true]

def flags (b q:Term d):Family d:=paint q (top b q) (first b.up q.up (index d))

theorem flags_computed (b q:Term d) (v:Fin d→ℕ) (m:ℤ→Bool)
    (prime:(q.eval v).Prime) (table:Table (b.eval v) (q.eval v) m):
    let out:=rows 0 m ((flags b q).rows v)
    (∀g<q.eval v,out ((top b q).eval v+g:ℕ)=decide (g=generator (q.eval v))) ∧
      agree ((top b q).eval v) out m:=by
  have cell (g:ℕ) (hg:g<q.eval v):
      Means (first b.up q.up (index d)) (extend v g) m ((top b q).eval v) (g=generator (q.eval v)):=by
    have h:=first_law b.up q.up (index d) (extend v g) m ((top b q).eval v)
      (by rwa [Term.lifted]) (by simpa only [Term.lifted,index,Term.eval,extend,Fin.lastCases_last] using hg)
      (by simp only [top,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted];exact le_rfl)
      (by simpa only [Term.lifted] using table)
    simpa only [Term.lifted,index,Term.eval,extend,Fin.lastCases_last] using h
  obtain ⟨at_,old⟩:=painted q (top b q) (first b.up q.up (index d)) v m (fun g hg=>(cell g hg).1)
  refine ⟨?_,old⟩
  intro g hg
  exact (at_ ⟨g,hg⟩).trans (Bool.eq_iff_iff.mpr ((cell g hg).2.trans (by simp)))

end Paper7.NativePrimePowerTable
#print axioms Paper7.NativePrimePowerTable.flags_computed
