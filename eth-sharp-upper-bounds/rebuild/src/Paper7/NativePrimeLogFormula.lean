import Paper7.NativePrimeGeneratorFormula

namespace Paper7.NativePrimePowerTable
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree
  PermissionExposedPackingFormula NativePrimeLogarithm
open CircuitLanguages.Preparation.ResidueSlices

theorem reading (b q t g a:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (dst:ℕ)
    (tq:t.eval v<q.eval v) (gq:g.eval v<q.eval v) (aq:a.eval v<q.eval v)
    (cap:(top b q).eval v≤dst) (table:Table (b.eval v) (q.eval v) m):
    Means (.bit (addr b q t g a)) v m dst (power (q.eval v) (g.eval v) (t.eval v)=a.eval v):=by
  apply read_
  · rw [loc]
    apply (Cuboid.inside (b.eval v) (q.eval v) (q.eval v) (q.eval v) (t.eval v) (g.eval v) (a.eval v) tq gq aq).trans_le
    simpa only [top,Term.plus,Term.eval,Bin.eval,Term.times_value] using cap
  · rw [loc,table _ tq _ gq _ aq,decide_eq_true_eq];exact eq_comm

def firstExponent (b q g a e:Term d):Formula d:=.binary (· && ·)
  (.bit (addr b q e g a))
  (.same false (.any e (.bit (addr b.up q.up (index d) g.up a.up))))

theorem exponent_law (b q g a e:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (dst:ℕ)
    (eq_:e.eval v<q.eval v) (gq:g.eval v<q.eval v) (aq:a.eval v<q.eval v)
    (cap:(top b q).eval v≤dst) (table:Table (b.eval v) (q.eval v) m):
    Means (firstExponent b q g a e) v m dst
      (power (q.eval v) (g.eval v) (e.eval v)=a.eval v ∧
        ∀u<e.eval v,power (q.eval v) (g.eval v) u≠a.eval v):=by
  have old:Means (.any e (.bit (addr b.up q.up (index d) g.up a.up))) v m dst
      (∃u<e.eval v,power (q.eval v) (g.eval v) u=a.eval v):=by
    apply any_ _ _ _ _ _ _
    intro u hu
    have iv:(index d).eval (extend v u)=u:=by simp only [index,Term.eval,extend,Fin.lastCases_last]
    have bv:(top b.up q.up).eval (extend v u)=(top b q).eval v:=by
      simp only [top,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted]
    have h:=reading b.up q.up (index d) g.up a.up (extend v u) m dst
      (by rw [iv,Term.lifted];omega) (by rwa [Term.lifted,Term.lifted])
      (by rwa [Term.lifted,Term.lifted]) (by rwa [bv]) (by simpa only [Term.lifted] using table)
    simpa only [Term.lifted,iv] using h
  apply equal (both _ _ (reading b q e g a v m dst eq_ gq aq cap table) (negative _ old))
  simp only [not_exists,not_and]

def logBase (b q:Term d):Term d:=(top b q).plus q
def selected (b q g a e:Term d):Formula d:=.binary (· && ·)
  (.bit ((top b q).plus g)) (firstExponent b q g a e)
def logEntry (b q a e:Term d):Formula d:=.binary (· && ·)
  (PermissionBarePublicFormula.formula (PermissionBarePhysicalField.less (.constant 0) a))
  (.any q (selected b.up q.up (index d) a.up e.up))

theorem log_law (b q a e:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (dst:ℕ)
    (prime:(q.eval v).Prime) (aq:a.eval v<q.eval v) (eq_:e.eval v<q.eval v-1)
    (cap:(logBase b q).eval v≤dst) (table:Table (b.eval v) (q.eval v) m)
    (flags:∀g<q.eval v,m ((top b q).eval v+g:ℕ)=decide (g=generator (q.eval v))):
    Means (logEntry b q a e) v m dst
      (0<a.eval v ∧ e.eval v=logarithm (q.eval v) (generator (q.eval v)) (a.eval v)):=by
  have lower:(top b q).eval v≤dst:=by change (top b q).eval v+q.eval v≤dst at cap;omega
  have loop_:Means (.any q (selected b.up q.up (index d) a.up e.up)) v m dst
      (∃g<q.eval v,g=generator (q.eval v) ∧ power (q.eval v) g (e.eval v)=a.eval v ∧
        ∀u<e.eval v,power (q.eval v) g u≠a.eval v):=by
    apply any_ _ _ _ _ _ _
    intro g gq
    let w:=extend v g;let G:=index d
    have gv:G.eval w=g:=by simp only [G,w,index,Term.eval,extend,Fin.lastCases_last]
    have tv:(top b.up q.up).eval w=(top b q).eval v:=by
      simp only [w,top,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted]
    have readflag:Means (.bit ((top b.up q.up).plus G)) w m dst (g=generator (q.eval v)):=by
      apply read_
      · change (top b.up q.up).eval w+G.eval w<dst
        rw [tv,gv];change (top b q).eval v+q.eval v≤dst at cap;omega
      · change m ((top b.up q.up).eval w+G.eval w:ℕ)=true ↔ _
        rw [tv,gv,flags g gq,decide_eq_true_eq]
    have exp_:=exponent_law b.up q.up G a.up e.up w m dst
      (by rw [Term.lifted,Term.lifted];omega) (by rw [gv,Term.lifted];exact gq)
      (by rwa [Term.lifted,Term.lifted]) (by rwa [tv]) (by simpa only [w,Term.lifted] using table)
    have both_:=both _ _ readflag exp_
    simpa only [gv,w,Term.lifted] using both_
  have pos:Means (PermissionBarePublicFormula.formula (PermissionBarePhysicalField.less (.constant 0) a))
      v m dst (0<a.eval v):=equal (PermissionBarePublicFormula.meaning _ v m dst)
        (PermissionBarePhysicalField.less_ (.constant 0) a v)
  apply equal (both _ _ pos loop_)
  obtain ⟨_,gb,gc⟩:=generator_ok (q.eval v) prime
  constructor
  · rintro ⟨positive,g,_,rfl,pow_,old⟩
    exact ⟨positive,(logarithm_first _ _ _ _ gc positive aq eq_).mp ⟨pow_,old⟩⟩
  · rintro ⟨positive,eq⟩
    exact ⟨positive,generator (q.eval v),gb,rfl,(logarithm_first _ _ _ _ gc positive aq eq_).mpr eq⟩

end Paper7.NativePrimePowerTable
#print axioms Paper7.NativePrimePowerTable.log_law
