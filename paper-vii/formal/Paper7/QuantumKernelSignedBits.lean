import Paper7.QuantumPairTableSource
import Paper7.NativePhysicalStreamMap

/-! Widen a signed three-bit gate coordinate at a genuinely read address.
The two stored bits distinguish all entries of the original gate set. -/
noncomputable section
namespace Paper7.QuantumKernelBits
open QuantumGates QuantumCyclotomic QuantumPolynomial NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation NativePhysicalSlots.Stream
open scoped Classical
def unitBit (i:ℕ) (z:ℤ):Bool:=if i=0 then decide (z≠0) else decide (z<0)
theorem finite (g:Double) (a b c d:Bool) (j:Fin 4):let z:=coords (pair g (a,b) (c,d)) j
    z=0 ∨z=1 ∨z= -1:=by cases g <;>cases a <;>cases b <;>cases c <;>cases d <;>fin_cases j <;> decide
theorem digits (w:ℕ) (z:ℤ) (small:z=0 ∨z=1 ∨z= -1):
    encode w (z:FinitePrecision.Word w)=List.ofFn (fun i:Fin w=>unitBit i.val z):=by
  rcases small with rfl|rfl|rfl
  · rw [show ((0:ℤ):FinitePrecision.Word w)=(0:ℕ) by simp,encode_cast,low_digits]
    congr 1;funext i;simp [unitBit]
  · rw [show ((1:ℤ):FinitePrecision.Word w)=(1:ℕ) by simp,encode_cast,low_digits]
    congr 1;funext i;apply Bool.eq_iff_iff.mpr;rw [Nat.testBit_one_eq_true_iff_self_eq_zero];by_cases e:i.val=0 <;>simp [unitBit,e]
  · rw [encode,low_digits];congr 1;funext i
    have pos:0<2^w:=by positivity
    have val_:((-1:ℤ):FinitePrecision.Word w).val=2^w-1:=by
      simp only [Int.cast_neg,Int.cast_one];change (-1:ZMod (2^w)).val=2^w-1
      generalize eq:2^w=k at pos ⊢;cases k with | zero=>omega | succ k=>exact ZMod.val_neg_one k
    rw [val_,Nat.testBit_two_pow_sub_one];simp [i.isLt,unitBit]
def extendBit (a i:Term k):Rel k:=
  .or (.and (.pure_ (.eq i (.constant 0))) (.read a))
    (.and (.not (.pure_ (.eq i (.constant 0)))) (.read (a.plus (.constant 2))))
def widened (a w:Term k):Plan k:=times w (put (extendBit a.up index))
theorem widened_ (a w:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C U:ℕ) (z:ℤ) (small:z=0∨z=1∨z= -1)
    (stored:view m (a.eval v) 3=encode 3 (z:FinitePrecision.Word 3)) (room:a.eval v+3≤C) (time_:w.eval v≤U):
    text_ U m C (widened a w) v=encode (w.eval v) (z:FinitePrecision.Word (w.eval v)):=by
  rw [digits 3 z small] at stored
  have lo:=view_field m (a.eval v) 3 _ stored (0:Fin 3)
  have hi:=view_field m (a.eval v) 3 _ stored (2:Fin 3)
  change m (a.eval v+0:ℕ)=unitBit 0 z at lo
  change m (a.eval v+2:ℕ)=unitBit 2 z at hi
  rw [Nat.add_zero] at lo
  have single (i:Fin (w.eval v)):text_ U m C (put (extendBit a.up index)) (extend v i.val)=[unitBit i.val z]:=by
    rw [one_];congr 1;apply determined
    change (((index.eval _=0) ∧ (a.up.eval _<C ∧ m (a.up.eval _:ℕ)=true)) ∨
      ((¬ index.eval _=0) ∧ ((a.up.eval _+2)<C ∧ m (a.up.eval _+2:ℕ)=true)))↔_
    simp only [Term.lifted,index_value,lo,hi,unitBit];by_cases e:i.val=0 <;>simp [e] <;>omega
  rw [widened,repeat_ _ _ _ _ _ _ time_,←List.map_coe_finRange,List.flatMap_map,digits _ z small]
  calc (List.finRange _).flatMap _=(List.finRange _).flatMap (fun i=>[unitBit i.val z]):=List.flatMap_congr (fun i _=>single i)
       _=_:=by rw [←List.map_eq_flatMap,←List.ofFn_eq_map]
#print axioms widened_
end Paper7.QuantumKernelBits
end
