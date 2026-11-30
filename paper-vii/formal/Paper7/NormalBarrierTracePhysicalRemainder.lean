import Paper7.NormalBarrierTracePhysicalHorner
import Paper7.NormalBarrierBinaryModulusSearch

/-! Actual polynomial long division starts with the implicit monic top bit
and consumes all low numerator digits. The zero test reads the generated
remainder, so the result is true precisely for divisibility in F₂[X]. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical
open QuadraticVerifier QuotientRecovery.BinaryBasis RankReduction.Tape PermissionBareRecordRelation
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
attribute [local instance] Classical.propDecidable

def leading (n base:Term k):Family k:=
  NativeGraphCounter.fill n base base (.pure_ (.eq index (.constant 0)))
def division (n q a count base:Term k):Family k:=
  .seq (leading n base) (horner n q a count base)
theorem leading_bit (m:Row (d+1)) (i:Fin (d+1)):
    bit (entry (push m (zeroWord (d+1)) 1) i)=decide (i.val=0):=by
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [push,shift,carry,zeroWord,entry_packed,bit]
  · simp [push,shift,carry,zeroWord,entry_packed,bit]

theorem remainder_word (n q a count base:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (modulus:Row (d+1)) (num:Row h) (nd:n.eval v=d+1) (digits:count.eval v=h)
    (qroom:q.eval v+(d+1)≤base.eval v) (aroom:a.eval v+h≤base.eval v)
    (mod_:Encodes m (q.eval v) modulus) (inp:Encodes m (a.eval v) num):
    let out:=rows 0 m ((division n q a count base).rows v)
    agree (base.eval v) out m ∧ Encodes out (base.eval v+(d+1)*h) (remainder modulus num).1:=by
  let middle:=rows 0 m ((leading n base).rows v)
  let top:=push modulus (zeroWord (d+1)) 1
  obtain ⟨save,initial⟩:=NativeGraphCounter.filled n base base (.pure_ (.eq index (.constant 0))) v m le_rfl
  have init:Encodes middle (base.eval v) top:=by
    intro i;apply (initial i.val (by rw [nd];exact i.isLt)).trans
    dsimp only [top];rw [leading_bit modulus i];apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Rel.holds,Test.holds,index_value,Term.eval]
  have original:Encodes middle (q.eval v) modulus:=by
    intro i;exact (save _ (by have:=i.isLt;omega)).trans (mod_ i)
  have word_:Encodes middle (a.eval v) num:=by
    intro i;exact (save _ (by have:=i.isLt;omega)).trans (inp i)
  have calc_:=horner_value n q a count base v middle modulus top (entry num) nd digits qroom aroom original word_ init
  simp only [division,Family.rows,rows_append]
  exact ⟨fun j hj=>(calc_.1 j hj).trans (save j hj),calc_.2⟩

def noBits (n a:Term k):Rel k:=.not (.ex n (.read (a.up.plus index)))
theorem noBits_exact (n a:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (r:Row h) (H:ℕ)
    (size_:n.eval v=h) (room:a.eval v+h≤H) (word_:Encodes m (a.eval v) r):
    (noBits n a).holds v m H ↔ isZero r=true:=by
  change (¬∃j<n.eval v,(a.up.plus index).eval (extend v j)<H ∧ m ((a.up.plus index).eval (extend v j))=true) ↔ _
  have loc (j:ℕ):(a.up.plus index).eval (extend v j)=a.eval v+j:=by
    change a.up.eval (extend v j)+index.eval (extend v j)=_;rw [Term.lifted,index_value]
  rw [size_];simp only [loc,isZero,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq]
  constructor
  · intro no i
    rcases field_zero_or_one (entry r i) with zero|one
    · exact zero
    · exfalso;apply no;refine ⟨i.val,i.isLt,by have:=i.isLt;omega,?_⟩
      rw [word_ i,one];decide
  · intro zero ⟨j,hj,_,bad⟩
    let i:Fin h:=⟨j,hj⟩;have read_:=word_ i
    change m (a.eval v+j:ℕ)=_ at read_
    rw [zero i] at read_;rw [read_] at bad;exact Bool.noConfusion bad

end Paper7.NormalBarrier.BinaryModulus.Physical
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.remainder_word
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.noBits_exact

