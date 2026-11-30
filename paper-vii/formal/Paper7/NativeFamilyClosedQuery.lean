import Paper7.NativeFamilyQueryPrinter
import Paper7.WordMultiTapeFamilyWindow
import Paper7.NativeBooleanPublicPrefix
import Paper7.NativeBooleanInputLists
import Paper7.NativeFamilyGuardTemplate
import Paper7.NativeArithmeticQueryCount

/-! One literalized Boolean query represents any fixed row family on
its genuine public prefix and exactly its declared private suffix. The
clock comes from its ordinary physical executor, uniformly in all bits. -/
namespace Paper7.NativeFamilyClosedQuery
open NativeBinary NativeBoolean WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat UniformTableau

def params:Fin k→Term (k+1):=fun i=>.var i.castSucc
def totalT (n:Term k):Term (k+1):=(Term.var (Fin.last k)).plus n.up
def supportT (n z:Term k):Term (k+1):=
  ((NativeFamilyGuard.parameters k).up.plus (totalT n)).plus z.up
def clockT (C e:ℕ):Term (k+1):=
  (Term.constant C).times (Fixed.power (((NativeFamilyGuard.parameters k).up).plus (.constant 1)) e)
def values (v:Fin k→ℕ) (pre:List Bool):Fin (k+1)→ℕ:=extend v pre.length

def description (F:Family k) (n z:Term k) (C e:ℕ) (v:Fin k→ℕ) (pre:List Bool):Description:=
  FamilyTableau.description F params (totalT n) (supportT n z) (clockT C e) z.up (values v pre)
def closed (F:Family k) (n z:Term k) (C e:ℕ) (v:Fin k→ℕ) (pre:List Bool):Description:=
  ⟨n.eval v,1,Specialize.specialized pre (n.eval v) (description F n z C e v pre).body⟩

theorem inputs (F:Family k) (n z:Term k) (C e:ℕ) (v:Fin k→ℕ) (pre:List Bool):
    (description F n z C e v pre).inputs=pre.length+n.eval v:=by
  change (totalT n).eval (values v pre)=_
  simp only [totalT,Term.plus,Term.eval,Bin.eval,values,extend,Fin.lastCases_last,Term.lifted]

theorem argument_values (v:Fin k→ℕ) (pre:List Bool):Family.Window.args params (values v pre)=v:=by
  funext i
  change extend v pre.length i.castSucc=v i
  exact Fin.lastCases_castSucc ..

theorem bounds (n z:Term k) (C e:ℕ) (v:Fin k→ℕ) (pre:List Bool):
    (∀j,(params j).eval (values v pre)≤(supportT n z).eval (values v pre)) ∧
    (totalT n).eval (values v pre)≤(supportT n z).eval (values v pre) ∧
    z.up.eval (values v pre)≤(supportT n z).eval (values v pre)+(clockT C e).eval (values v pre):=by
  have pv (j:Fin k):(params j).eval (values v pre)=v j:=congrFun (argument_values v pre) j
  have lift_ (t:Term k):t.up.eval (values v pre)=t.eval v:=Term.lifted t v pre.length
  have s:(supportT n z).eval (values v pre)=(NativeFamilyGuard.parameters k).eval v+
      (totalT n).eval (values v pre)+z.eval v:=by
    simp only [supportT,Term.plus,Term.eval,Bin.eval,lift_]
  rw [s,lift_]
  refine ⟨?_,by omega,by omega⟩
  intro j
  rw [pv]
  have h:=NativeFamilyGuard.parameters_bound v j
  omega

theorem valid (F:Family k) (n z:Term k) (C e:ℕ) (v:Fin k→ℕ) (pre:List Bool):
    NativeBoolean.Valid (18*(n.eval v+1)) (closed F n z C e v pre).body:=by
  apply Specialize.specialized_valid
  have h:=FamilyTableau.description_valid F params (totalT n) (supportT n z) (clockT C e) z.up (values v pre)
  change NativeBoolean.Valid (18*((description F n z C e v pre).inputs+1)) _ at h
  rw [inputs] at h
  exact h

theorem clocked (F:Family k):∃C e:ℕ,∀(n z:Term k) (v:Fin k→ℕ) (pre:List Bool) (x:Fin (n.eval v)→Bool),
    NativeBoolean.run (closed F n z C e v pre).body
      (NativeBoolean.initial (R:=FinitePrecision.Word 1) (inputPorts (n.eval v)) x) 0=
      NativeBoolean.bit (rows 0 (NativeBinary.memory (pre++List.ofFn x)) (F.rows v) (z.eval v)):=by
  obtain ⟨C,e,physical⟩:=F.physical
  refine ⟨C,e,?_⟩
  intro n z v pre x
  let pv:=values v pre
  let N:=(NativeFamilyGuard.parameters k).eval v
  have ordinary:=physical v N (NativeFamilyGuard.parameters_bound v) (NativeBinary.memory (pre++List.ofFn x))
  obtain ⟨t,ht,data,halt⟩:=ordinary
  have time:(clockT C e).eval pv=C*(N+1)^e:=by
    simp only [clockT,Term.times_value,Fixed.power_value,Term.plus,Term.eval,Bin.eval,pv,values,Term.lifted,N]
  have b:=bounds n z C e v pre
  let inp:=Specialize.inputBits pre x
  have inpLen:(description F n z C e v pre).inputs=pre.length+n.eval v:=inputs F n z C e v pre
  let bits:Fin (description F n z C e v pre).inputs→Bool:=fun i=>inp (finCongr inpLen i)
  have file_:List.ofFn bits=pre++List.ofFn x:=by
    rw [show List.ofFn bits=List.ofFn inp from (List.ofFn_congr inpLen.symm inp).symm]
    simp only [inp,Specialize.inputBits,List.ofFn_fin_append,List.ofFn_get]
  have h:=FamilyTableau.description_value (R:=FinitePrecision.Word 1) F params (totalT n) (supportT n z)
    (clockT C e) z.up pv b.1 b.2.1 b.2.2 bits
  rw [file_,show (fun j=>(params j).eval pv)=v from argument_values v pre,time] at h
  have loc:z.up.eval pv=z.eval v:=Term.lifted z v pre.length
  rw [loc,←Nat.add_sub_of_le ht,Sequential.run_add,Sequential.halted_run _ _ halt] at h
  rw [FamilyTableau.dataTape,data] at h
  have before:NativeBoolean.run (description F n z C e v pre).body
      (NativeBoolean.initial (R:=FinitePrecision.Word 1) (inputPorts (pre.length+n.eval v)) inp) 0=
      NativeBoolean.run (description F n z C e v pre).body
        (NativeBoolean.initial (inputPorts (description F n z C e v pre).inputs) bits) 0:=by
    apply congrArg (fun m=>NativeBoolean.run _ m 0)
    apply NativeBoolean.initial_same_file
    rw [file_]
    simp only [inp,Specialize.inputBits,List.ofFn_fin_append,List.ofFn_get]
  change NativeBoolean.run (Specialize.specialized _ _ _) _ 0=_
  rw [Specialize.specialized_value]
  · exact before.trans h
  · have legal:=FamilyTableau.description_valid F params (totalT n) (supportT n z) (clockT C e) z.up pv
    change NativeBoolean.Valid (18*((description F n z C e v pre).inputs+1)) _ at legal
    rwa [inputs] at legal

#print axioms valid
#print axioms clocked
end Paper7.NativeFamilyClosedQuery
