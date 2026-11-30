import Paper7.QuantumFairPhysicalSix
import Paper7.NativeDfsExternalCycle

/-! Two actual data cells hold the call status and the next fair bit.
Changing just these cells preserves every bit of the archived payload
and both physical presence tracks. -/
namespace Paper7.QuantumFairPhysical
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized
open NativeDfsControl NativeDfsControl.Exchange NativeDfsControl.Exchange.Controller
open CircuitLanguages.Preparation.Scratch.Map
theorem data_cell (x:List Bool) (j:ℕ):cell x j 0=x[j]?.getD false:=by
  by_cases eq:j<x.length
  · simp [cell,RawWriter.sourceCell,Fields.word,eq]
  · simp [cell,RawWriter.sourceCell,Fields.word,eq]
theorem second_status (k:ℕ) (h f:Bool) (x:List Bool):filePair (Controller.source h (f::x)) [] (slot k 0) 3 0=f:=by
  change cell ([true,h,true]++f::(pairs x++[false])) 3 0=f
  exact (raw_here [true,h,true] (pairs x++[false]) f).1
theorem changed (h f:Bool) (x:List Bool) (z:ℤ) (b:Fin 2):
    (if z=1 ∧ b=0 then false else if z=3 ∧ b=0 then f else cell (Controller.source h (false::x)) z b)=
      cell (Controller.source false (f::x)) z b:=by
  by_cases neg:z<0
  · simp [negative _ neg,show z≠1 by omega,show z≠3 by omega]
  obtain ⟨j,rfl⟩:∃j:ℕ,(j:ℤ)=z:=⟨z.toNat,by omega⟩
  fin_cases b
  · change (if (j:ℤ)=1 ∧ (0:Fin 2)=0 then false else if (j:ℤ)=3 ∧ (0:Fin 2)=0 then f else cell _ (j:ℤ) 0)=cell _ (j:ℤ) 0
    simp only [and_true,eq_self,data_cell]
    change (if (j:ℤ)=1 then false else if (j:ℤ)=3 then f else (true::h::true::false::(pairs x++[false]))[j]?.getD false)=
      (true::false::true::f::(pairs x++[false]))[j]?.getD false
    cases j with
    | zero=>rfl
    | succ j=>cases j with
      | zero=>rfl
      | succ j=>cases j with
        | zero=>rfl
        | succ j=>cases j with
          | zero=>rfl
          | succ j=>
            rw [if_neg (by omega),if_neg (by omega)];rfl
  · change (if (j:ℤ)=1 ∧ (1:Fin 2)=0 then false else if (j:ℤ)=3 ∧ (1:Fin 2)=0 then f else cell _ (j:ℤ) 1)=cell _ (j:ℤ) 1
    simp [Exchange.live,source_length]
theorem patched (k:ℕ) (f:Bool) (x:List Bool):
    field (slot k 0) 1 (field (slot k 0) 3 (filePair (Controller.source true (false::x)) []) (some f)) (some false)=
      filePair (Controller.source false (f::x)) []:=by
  funext i z b
  by_cases hit:i=slot k 0
  · subst i;simp only [field,true_and,Option.getD_some,uploaded,show (slot k 0).val=0 from rfl,if_true]
    exact changed true f x z b
  · have neq:i.val≠0:=fun eq=>hit (Fin.ext eq)
    simp [field,hit,uploaded,neq]
#print axioms patched
end Paper7.QuantumFairPhysical
