import Paper7.NativePublicRange
import Paper7.NativeBooleanFold

/-! Every actual choice field is compared against the public legal
rectangle bound in one conjunction loop. No decoded-value advice is read. -/
namespace Paper7.NativeRangeAll
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  CircuitLanguages.Preparation

def wide:Term 6:=(Term.var 0).plus (.constant 1)
def fieldT:Term 6:=(Term.var 3).plus (wide.times (.var 5))
def check:Family 6:=NativePublicRange.code wide (.var 1) fieldT wide (.var 4)
def inner:Family 6:=NativeBooleanFold.step check (NativePublicRange.result wide (.var 1) (.var 4)) (.var 4)
def family:Family 5:=.each (.var 2) inner

theorem value (s limit N fields acc:ℕ) (m:ℤ→Bool)
    (fit:fields+(s+1)*N≤acc) (positive:0<limit) (width:limit≤2^(s+1)):
    let v:Fin 5→ℕ:=![s,limit,N,fields,acc]
    let out:=rows 0 m (family.rows v)
    (∀j:ℕ,j<acc → out j=m j) ∧
      out acc=(m acc && (List.range N).all (fun j=>decide (ResidueSlices.number m (fields+(s+1)*j) (s+1)<limit))):=by
  let v:Fin 5→ℕ:=![s,limit,N,fields,acc]
  let term:=fun j=>decide (ResidueSlices.number m (fields+(s+1)*j) (s+1)<limit)
  have small:limit<2^(s+1+1):=by
    rw [pow_succ]
    have pos:=Nat.two_pow_pos (s+1)
    omega
  have step_:∀i,i<N → ∀mem:ℤ→Bool,(∀j:ℕ,j<acc → mem j=m j) →
      (∀j:ℕ,j<acc → rows 0 mem (inner.rows (extend v i)) j=mem j) ∧
        rows 0 mem (inner.rows (extend v i)) acc=(mem acc && term i):=by
    intro i hi mem saved
    have fieldEnd:fields+(s+1)*i+(s+1)≤acc:=by
      have le_:=Nat.mul_le_mul_left (s+1) (show i+1≤N by omega)
      rw [Nat.mul_add,Nat.mul_one] at le_;omega
    have same:ResidueSlices.number mem (fields+(s+1)*i) (s+1)=
        ResidueSlices.number m (fields+(s+1)*i) (s+1):=by
      apply congrArg FiniteThreshold.number
      funext j
      exact saved _ (by have:=j.isLt;omega)
    have raw:=NativePublicRange.value wide (.var 1) fieldT wide (.var 4) (extend v i) mem
      (by simp only [fieldT,wide,Term.plus,Term.times_value,Term.eval,Bin.eval];change fields+(s+1)*i+(s+1)≤acc+1;omega)
      (by simp only [wide,Term.plus,Term.eval,Bin.eval];omega) positive small
    have checked:rows 0 mem (check.rows (extend v i))
        ((NativePublicRange.result wide (.var 1) (.var 4)).eval (extend v i))=term i:=by
      have bit:=raw.2
      have fv:fieldT.eval (extend v i)=fields+(s+1)*i:=by
        simp only [fieldT,wide,Term.plus,Term.times_value,Term.eval,Bin.eval]
        rfl
      have wv:wide.eval (extend v i)=s+1:=rfl
      rw [fv,wv] at bit
      rw [same] at bit
      exact bit
    exact NativeBooleanFold.step_value check (NativePublicRange.result wide (.var 1) (.var 4)) (.var 4)
      (extend v i) mem (term i) raw.1 checked
  exact NativeBooleanFold.all_from m m acc N (fun i=>inner.rows (extend v i)) term (fun _ _=>rfl) step_

#print axioms value
end Paper7.NativeRangeAll
