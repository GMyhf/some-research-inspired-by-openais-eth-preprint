import Paper7.QuantumKernelSignedBits
import Paper7.QuantumLocalArithmeticFile

/-! Assemble one local integer-ring element in the exact ordered
four-word format consumed by the original arithmetic circuit. -/
noncomputable section
namespace Paper7.QuantumKernelBits
open QuantumGates QuantumCyclotomic QuantumPolynomial NativeBinary NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
def four (p:Fin 4→Plan k):Plan k:=.seq (p 0) (.seq (p 1) (.seq (p 2) (p 3)))
theorem four_ (p:Fin 4→Plan k) (w U:ℕ) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (z:Word)
    (each_:∀j,text_ U m C (p j) v=encode w (coords z j:FinitePrecision.Word w)):
    text_ U m C (four p) v=QuantumLocalArithmetic.words w z:=by
  change _++(_++(_++_))=_
  rw [each_ 0,each_ 1,each_ 2,each_ 3]
  simp [QuantumLocalArithmetic.words,NativeMonicHorner.coefficients,NativeMoment.blocks,NativeMonicHorner.extension,
    show List.range (3+1)=[0,1,2,3] from rfl]
def canonical (one_:Bool) (w:Term k):Plan k:=
  four (fun j=>times w (put (if one_ && decide (j=0) then .pure_ (.eq index (.constant 0)) else no)))
theorem canonical_ (one_:Bool) (w:Term k) (U:ℕ) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (fee:w.eval v≤U):
    text_ U m C (canonical one_ w) v=QuantumLocalArithmetic.words (w.eval v) (if one_ then one else zero):=by
  classical
  apply four_;intro j
  let z:=coords (if one_ then one else zero) j
  have small:z=0∨z=1∨z= -1:=by cases one_ <;>fin_cases j <;>decide
  rw [repeat_ _ _ _ _ _ _ fee,←List.map_coe_finRange,List.flatMap_map,digits _ _ small]
  have single (i:Fin (w.eval v)):
      text_ U m C (put (if one_ && decide (j=0) then .pure_ (.eq index (.constant 0)) else no)) (extend v i.val)=[unitBit i.val z]:=by
    rw [NativePhysicalSlots.Stream.one_];congr 1;apply determined
    by_cases h:i.val=0 <;>cases one_ <;>fin_cases j <;>
      simp [z,coords,QuantumCyclotomic.one,QuantumCyclotomic.zero,unitBit,h,no,yes,Rel.holds,Test.holds,index_value,Term.eval]
  calc (List.finRange _).flatMap _=(List.finRange _).flatMap (fun i=>[unitBit i.val z]):=List.flatMap_congr (fun i _=>single i)
       _=_:=by rw [←List.map_eq_flatMap,←List.ofFn_eq_map]
def pickBit (r:Rel k) (p:Bool→Plan k):Plan k:=switch r (p true) (p false)
theorem pick_ (r:Rel k) (p:Bool→Plan k) (v:Fin k→ℕ) (m:ℤ→Bool) (C U:ℕ) (b:Bool)
    (matched:r.holds v m C↔b=true):text_ U m C (pickBit r p) v=text_ U m C (p b) v:=by
  rw [pickBit,switch_];cases b <;>simp_all
#print axioms canonical_
end Paper7.QuantumKernelBits
end
