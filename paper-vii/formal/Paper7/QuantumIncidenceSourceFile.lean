import Paper7.QuantumSourceIncidences
import Paper7.NativeFamilySubcall

/-! Both the chronological rank and every endpoint flag are computed
from the same original source. The second pass gets a clean physical
copy of that finite file and preserves the whole original rank bank. -/
namespace Paper7.QuantumIncidenceBank
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumGateBytes QuantumGateWalk NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open QuantumGateFlags (lengthT doubleKeys boundary atCount)
def cap:Term 1:=(lengthT.plus (((Term.constant 2).times (lengthT.plus (.constant 1))).times (lengthT.plus (.constant 1)))).plus (.constant 1)
def flags:Family 1:=bare program cap
def args:Fin 1→Term 1:=fun _=>lengthT
def joint:Family 1:=.seq (QuantumGateFlags.ranking doubleKeys)
  (NativeFamilySubcall.code flags args lengthT (.constant 0) boundary cap)
def end_:Term 1:=boundary.plus cap
theorem safe (gs:List (Gate n)) (x z:Basis n) (t:ℕ) (ht:t<(write gs x z).length) (s:Bool) (i:Fin n):
    let L:=(write gs x z).length
    cell L t s.toNat i.val<cap.eval (fun _:Fin 1=>L):=by
  let L:=(write gs x z).length;have nL:n≤L:=by change n≤(write gs x z).length;rw [length_];omega
  have side:s.toNat<2:=by cases s <;>decide
  have lt:2*t+s.toNat+1≤2*(L+1):=by change t<L at ht;omega
  have ord:=Nat.mul_le_mul_right (L+1) lt;rw [Nat.succ_mul] at ord
  have iv:=i.isLt
  simp only [cap,lengthT,Term.plus,Term.times_value,Term.eval,Bin.eval,cell]
  change L+(2*t+s.toNat)*(L+1)+i.val<L+(2*(L+1))*(L+1)+1;omega
theorem seeds (gs:List (Gate n)) (x z:Basis n):
    let bs:=write gs x z;let L:=bs.length;let v:=fun _:Fin 1=>L;let q:=rows 0 (memory bs) (joint.rows v)
    (∀a j:ℕ,a≤L→j≤L→q (atCount L a j)=decide (j=stages (gs.take a))) ∧
    ∀t:ℕ,t<L→∀(s:Bool)(i:Fin n),q (boundary.eval v+cell L t s.toNat i.val:ℕ)=mark gs t s i.val:=by
  let bs:=write gs x z;let L:=bs.length;let v:=fun _:Fin 1=>L;let m:=memory bs
  let r:=rows 0 m ((QuantumGateFlags.ranking doubleKeys).rows v)
  have room:L≤boundary.eval v:=by
    simp only [boundary,PermissionBarePrefixMachine.gridA,PermissionBarePrefixMachine.wide,PermissionBarePrefixMachine.unitA,PermissionBarePrefixMachine.base,Term.plus,Term.times_value,Term.eval,Bin.eval,lengthT];change L≤L+L+1+(L+1)+_;omega
  have init:view r 0 L=bs:=by
    have as_:=QuantumGateWalk.unwrapped (QuantumGateFlags.fields doubleKeys) QuantumGateFlags.flagLimit gs x z (fun j m=>QuantumGateFlags.old _ _ _ _ _ _ m)
    let ideal_:=fun t=>ideal (QuantumGateFlags.fields doubleKeys) gs (parameters L n n.size) t
    have keep:agree L (rows 0 m ((List.range gs.length).flatMap ideal_)) m:=by
      have inv (k:ℕ) (hk:k≤gs.length):agree L (rows 0 m ((List.range k).flatMap ideal_)) m:=by
        induction k with
        | zero=>exact fun _ _=>rfl
        | succ k ih=>
          have live:k<gs.length:=by omega
          rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
          rw [show ideal_ k=(QuantumGateFlags.fields doubleKeys).rows (regs (parameters L n n.size) k gs[k]) from dif_pos live]
          intro a ha;exact (QuantumGateFlags.old _ _ _ _ _ _ _ a ha).trans (ih live.le a ha)
      exact inv _ le_rfl
    have flags_:=fun j (hj:j<L)=>(as_ j (hj.trans_le (Nat.le_add_right L L))).trans (keep j hj)
    have grid:=PermissionBarePrefixMachine.generated lengthT lengthT v _ (QuantumGateFlags.flag doubleKeys gs)
      (fun j hj=>(as_ (L+j) (by change j<L at hj;change L+j<L+L;omega)).trans (QuantumGateFlags.collected doubleKeys gs x z j))
    have r_ (j:ℕ) (hj:j<L):r j=m j:=by
      simp only [r,QuantumGateFlags.ranking,Family.rows,rows_append]
      exact (grid.1 j (by change j<L+L;omega)).trans (flags_ j hj)
    exact (below_view m r L 0 L r_ (by omega)).trans (by simpa only [List.nil_append,List.append_nil,List.length_nil] using PermissionExposedInputFile.at_slice [] bs [])
  obtain ⟨save,load⟩:=NativeFamilySubcall.value flags args lengthT (.constant 0) boundary cap v r bs rfl (by change 0+L≤_;omega) init
  simp only [joint,Family.rows,rows_append];constructor
  · intro a j ha hj
    change a≤L at ha;change j≤L at hj
    have lt:atCount L a j<boundary.eval v:=by
      simp only [atCount,PermissionExposedShiftMachine.spot,Cuboid.index,Nat.one_mul,Nat.zero_mul,Nat.add_zero,boundary,PermissionBarePrefixMachine.gridA,PermissionBarePrefixMachine.wide,PermissionBarePrefixMachine.unitA,PermissionBarePrefixMachine.base,Term.plus,Term.times_value,Term.eval,Bin.eval,lengthT]
      change 2*L+1+(L+1)+a*(L+1)+j<L+L+1+(L+1)+(L+1)*(L+1)
      have ord:=Nat.mul_le_mul_right (L+1) ha;rw [Nat.succ_mul L (L+1)];omega
    refine (save _ lt).trans ((QuantumGateFlags.counted doubleKeys gs x z a j ha hj).trans ?_)
    rw [QuantumGateFlags.prefixes doubleKeys gs count2 (fun g=>(QuantumGateFlags.kinds g).1)]
    exact congrArg (fun z=>decide (j=z)) (stages_eq _).symm
  · intro t ht s i;let a:=cell L t s.toNat i.val
    have lt:a<cap.eval v:=safe gs x z t ht s i
    have raw:=QuantumGateWalk.unwrapped program cap gs x z (fun j m=>source _ _ _ _ _ m) a lt
    exact (load a (lt.trans (NativeFamilySubcall.live_bound flags args lengthT cap v))).trans (raw.trans (collected gs x z t s i))
#print axioms seeds
end Paper7.QuantumIncidenceBank
