import Paper7.NativeCRTMultiplierProgram

/-! Actual finite-field multiply-add from three physical one-hot banks. -/
namespace Paper7.NativePrimeHorner
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree
  PermissionExposedPackingFormula PermissionBareRecordRelation PermissionBarePhysicalField
  CircuitLanguages.Preparation.ResidueSlices

def field (q gen acc coeff:Term k):PermissionBarePhysicalField.Field k:=
  (((NativeCRTMultiplier.selection q acc).mul (NativeCRTMultiplier.selection q gen)).add
    (NativeCRTMultiplier.selection q coeff)).rem (input q)
def step (q gen acc coeff cap:Term k):Family k:=
  paint q cap ((field q gen acc coeff).test.compile cap.up)

theorem computed (q gen acc coeff cap:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (g x c:ℕ)
    (pos:0<q.eval v) (gq:g<q.eval v) (xq:x<q.eval v) (cq:c<q.eval v)
    (gf:gen.eval v+q.eval v≤cap.eval v)
    (af:acc.eval v+q.eval v≤cap.eval v)
    (cf:coeff.eval v+q.eval v≤cap.eval v)
    (gb:∀j<q.eval v,m (gen.eval v+j:ℕ)=decide (j=g))
    (ab:∀j<q.eval v,m (acc.eval v+j:ℕ)=decide (j=x))
    (cb:∀j<q.eval v,m (coeff.eval v+j:ℕ)=decide (j=c)):
    let out:=rows 0 m ((step q gen acc coeff cap).rows v)
    (∀j<q.eval v,out (cap.eval v+j:ℕ)=decide (j=(x*g+c)%q.eval v)) ∧
      agree (cap.eval v) out m:=by
  have G:=NativeCRTMultiplier.selected q gen v m (cap.eval v) g gq gf gb
  have X:=NativeCRTMultiplier.selected q acc v m (cap.eval v) x xq af ab
  have C:=NativeCRTMultiplier.selected q coeff v m (cap.eval v) c cq cf cb
  have ok:Exact (field q gen acc coeff) v m (cap.eval v) ((x*g+c)%q.eval v):=
    ((X.times G).plus C).mod (entered q v m (cap.eval v)) pos
  have meaning_ (j:ℕ):Means ((field q gen acc coeff).test.compile cap.up)
      (extend v j) m (cap.eval v) (j=(x*g+c)%q.eval v):=by
    have h:=(field q gen acc coeff).test.compiled cap.up (extend v j) m
    simp only [Term.lifted] at h
    exact equal h (ok.2 j)
  obtain ⟨bits,old⟩:=painted q cap ((field q gen acc coeff).test.compile cap.up) v m
    (fun j _=>(meaning_ j).1)
  refine ⟨?_,old⟩
  intro j hj
  exact (bits ⟨j,hj⟩).trans (Bool.eq_iff_iff.mpr ((meaning_ j).2.trans (by simp)))

end Paper7.NativePrimeHorner
#print axioms Paper7.NativePrimeHorner.computed
