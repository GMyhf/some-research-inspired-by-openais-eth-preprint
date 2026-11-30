import Paper7.NativeValueBatchBits
import Paper7.NativeDfsArchiveKeys

/-! Ordinary comparison of two complete arbitrary binary files reads
the advertised lengths and checks every occupied bit in both windows. -/
noncomputable section
namespace Paper7.NativeValueOracle.WordCompare
open NativeDfsControl NativeDfsControl.Files NativePhysicalSlots.Stream NativeBinary PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

abbrev P:=Files.Word×Files.Word
def src (x:P):Files.Word:=pair x.1 x.2
def payload (x:P):Files.Word:=x.1++x.2

theorem equal:Prints src (fun x=>[decide (x.1=x.2)]):=by
  classical
  let ns:=fun x:P=>![x.1.length,x.2.length]
  let l:Term 2:=.var 0;let r:Term 2:=.var 1;let z:Term 2:=.constant 0
  let C:=l.plus r;let U:=C.plus (.constant 1)
  let test:Rel 2:=.and (.pure_ (.eq l r)) (Archive.equal l z l)
  let p:=copy src
  have dims (j:Fin 2):Prints src (fun x=>tally (ns x j)):=by fin_cases j;exact p.first.length_;exact p.second.length_
  let F:Family 2:=.empty
  have pre:=frame src (by decide:2≤252) ns payload dims (p.first.append p.second)
  obtain ⟨D,o,f,A,e,clk,written⟩:=physical (by decide:2≤252) F (put test) U C
  apply pre.raw clk;intro x
  let v:=ns x;let m:=memory (payload x);let cap:=x.1.length+x.2.length
  have u:U.eval v=cap+1:=rfl
  have w:=written v (payload x) (u ▸ Nat.zero_lt_succ _)
  apply w.trans;rw [one_]
  apply congrArg (fun b=>[b]);apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,decide_eq_true_eq]
  change ((x.1.length=x.2.length) ∧ (Archive.equal l z l).holds v m cap) ↔ x.1=x.2
  by_cases len:x.1.length=x.2.length
  · rw [and_iff_right len]
    let L:=x.1.length;let a:=x.1.get;let b:Fin L→Bool:=fun i=>x.2.get (i.cast len)
    have R:List.ofFn b=x.2:=by
      apply List.ext_getElem
      · rw [List.length_ofFn];exact len
      · intro i lh rh;simp only [List.getElem_ofFn,b,List.get_eq_getElem];rfl
    have A_:List.ofFn a=x.1:=List.ofFn_get _
    have ready:=view_split m 0 x.1 x.2 (memory_view (payload x))
    have right:view m x.1.length x.1.length=List.ofFn b:=by
      rw [show view m x.1.length x.1.length=view m x.1.length x.2.length from congrArg (view m x.1.length) len]
      simpa only [Nat.zero_add] using ready.2.trans R.symm
    have e:=Archive.equal_ l z l v m cap L a b rfl (by change 0+x.1.length≤x.1.length+x.2.length;omega)
      (by change x.1.length+x.1.length≤x.1.length+x.2.length;omega)
      (ready.1.trans A_.symm) right
    rw [e];constructor
    · intro h;exact A_.symm.trans ((congrArg List.ofFn h).trans R)
    · intro h;exact List.ofFn_inj.mp (A_.trans (h.trans R.symm))
  · simp only [len,false_and,false_iff];intro eq;exact len (congrArg List.length eq)

end Paper7.NativeValueOracle.WordCompare
#print axioms Paper7.NativeValueOracle.WordCompare.equal
