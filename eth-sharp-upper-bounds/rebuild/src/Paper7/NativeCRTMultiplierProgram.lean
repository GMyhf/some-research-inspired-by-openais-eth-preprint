import Paper7.NativeCRTMultiplierField
import Paper7.CircuitLanguageResidueSlices

/-! A CRT step reads three genuine residue banks. Only the small
prime and physical addresses are numerical loop parameters. The
possibly large modulus and accumulated answer never become unary
parameters of this routine. -/
namespace Paper7.NativeCRTMultiplier
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree
  PermissionExposedPackingFormula PermissionBareRecordRelation PermissionBarePhysicalField
  CircuitLanguages.Preparation.ResidueSlices NativeIntegerCRT

def residueField (q mr xr rr:Term k):PermissionBarePhysicalField.Field k:=
  multiplierField (input q) (selection q mr) (selection q xr) (selection q rr)

def program (q mr xr rr cap:Term k):Family k:=
  paint q cap ((residueField q mr xr rr).test.compile cap.up)

theorem computed (q mr xr rr cap:Term k) (v:Fin k→ℕ) (mem:ℤ→Bool) (M X r:ℕ)
    (prime:(q.eval v).Prime) (unit_:M%q.eval v≠0) (rq:r<q.eval v)
    (mf:mr.eval v+q.eval v≤cap.eval v)
    (xf:xr.eval v+q.eval v≤cap.eval v)
    (rf:rr.eval v+q.eval v≤cap.eval v)
    (mb:∀j<q.eval v,mem (mr.eval v+j:ℕ)=decide (j=M%q.eval v))
    (xb:∀j<q.eval v,mem (xr.eval v+j:ℕ)=decide (j=X%q.eval v))
    (rb:∀j<q.eval v,mem (rr.eval v+j:ℕ)=decide (j=r)):
    let out:=rows 0 mem ((program q mr xr rr cap).rows v)
    (∀j<q.eval v,out (cap.eval v+j:ℕ)=decide (j=multiplier M X r (q.eval v))) ∧
      agree (cap.eval v) out mem:=by
  have selectedM:=selected q mr v mem (cap.eval v) (M%q.eval v)
    (Nat.mod_lt _ prime.pos) mf mb
  have selectedX:=selected q xr v mem (cap.eval v) (X%q.eval v)
    (Nat.mod_lt _ prime.pos) xf xb
  have selectedR:=selected q rr v mem (cap.eval v) r rq rf rb
  have ok:Exact (residueField q mr xr rr) v mem (cap.eval v)
      (multiplier M X r (q.eval v)):=by
    exact multiplied (entered q v mem (cap.eval v)) selectedM selectedX selectedR prime
      (by simpa only [Nat.mod_mod] using unit_)
  have meaning_ (j:ℕ):Means ((residueField q mr xr rr).test.compile cap.up)
      (extend v j) mem (cap.eval v) (j=multiplier M X r (q.eval v)):=by
    have h:=(residueField q mr xr rr).test.compiled cap.up (extend v j) mem
    simp only [Term.lifted] at h
    exact equal h (ok.2 j)
  obtain ⟨bits,old⟩:=painted q cap ((residueField q mr xr rr).test.compile cap.up) v mem
    (fun j _=>(meaning_ j).1)
  refine ⟨?_,old⟩
  intro j hj
  exact (bits ⟨j,hj⟩).trans (Bool.eq_iff_iff.mpr ((meaning_ j).2.trans (by simp)))

end Paper7.NativeCRTMultiplier
#print axioms Paper7.NativeCRTMultiplier.computed
