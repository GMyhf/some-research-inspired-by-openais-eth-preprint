import Paper7.NativeMeasuredSlice

/-! The conditional output driver emits exactly the prescribed prefix
at the computed length, retaining all zero payload bits within it. -/
namespace Paper7.NativeMeasuredSlice
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Flat Interpreter
open CircuitLanguages CircuitLanguages.Preparation

def selection (cap base:Term d):FamilyFile.Selection d:=
  ⟨cap,base.up.plus (ResidueSlices.index d),(base.plus cap).up.plus (ResidueSlices.index d)⟩

theorem pairs (cap base:Term d) (v:Fin d→ℕ):
    (selection cap base).pairs v=(List.range (cap.eval v)).map (fun i=>(base.eval v+i,base.eval v+cap.eval v+i)):=by
  simp only [selection,FamilyFile.Selection.pairs,Term.plus,Term.eval,Bin.eval,Term.lifted,ResidueSlices.index,extend,Fin.lastCases_last]

theorem guarded (xs:List ℕ) (m:ℤ→Bool) (a src n:ℕ) (flag:∀i∈xs,m (a+i:ℕ)=decide (i<n)):
    Guarded.fields m 0 (xs.map (fun i=>(a+i,src+i)))=(xs.filter (fun i=>decide (i<n))).map (fun i=>m (src+i:ℕ)):=by
  induction xs with
  | nil=>rfl
  | cons i xs ih=>
    have p:=flag i List.mem_cons_self
    have tail:=ih (fun j h=>flag j (List.mem_cons_of_mem _ h))
    cases h:decide (i<n) <;>simp only [List.map_cons,Guarded.fields,Int.zero_add,p,h,List.filter_cons,
      ↓reduceIte,Bool.false_eq_true,List.map_cons,tail]

theorem smaller (n cap:ℕ) (le_:n≤cap):(List.range cap).filter (fun i=>decide (i<n))=List.range n:=by
  have form:cap=n+(cap-n):=by omega
  have first_:(List.range n).filter (fun i=>decide (i<n))=List.range n:=by
    apply List.filter_eq_self.mpr;intro j h;exact decide_eq_true (List.mem_range.mp h)
  have rest:((List.range (cap-n)).map (n+·)).filter (fun j=>decide (j<n))=[]:=by
    apply List.filter_eq_nil_iff.mpr;intro j h;obtain ⟨i,_,rfl⟩:=List.mem_map.mp h;simp
  rw [form,List.range_add,List.filter_append,first_,rest,List.append_nil]

theorem view_range (m:ℤ→Bool) (src n:ℕ):view m src n=(List.range n).map (fun i=>m (src+i:ℕ)):=by
  rw [view_ofFn];apply List.ext_getElem <;>simp

theorem readout (cap base:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (n:ℕ) (nle:n≤cap.eval v)
    (flag:∀i<cap.eval v,m (base.eval v+i:ℕ)=decide (i<n)):
    Guarded.fields m 0 ((selection cap base).pairs v)=view m (base.eval v+cap.eval v) n:=by
  rw [pairs,guarded _ _ _ _ n (fun i h=>flag i (List.mem_range.mp h)),smaller n _ nle,view_range]

end Paper7.NativeMeasuredSlice
#print axioms Paper7.NativeMeasuredSlice.readout
