import Paper7.NormalBarrierTracePhysicalPush
import Paper7.NormalBarrierBinaryModulusArithmetic

noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical
open QuadraticVerifier QuotientRecovery.BinaryBasis RankReduction.Tape
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open PermissionBareRecordRelation
attribute [local instance] Classical.propDecidable
def xorCode (n x y flag dst:Term k):Family k:=
  NativeGraphCounter.fill n dst dst (parity (.read (x.up.plus index)) (.and (.read flag.up) (.read (y.up.plus index))))
def plusIf (x y:Row n) (c:F):=if c=0 then x else addRow x y
theorem xor_written (n x y flag dst:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (a b:Row z) (c:F)
    (size_:n.eval v=z) (bounds:x.eval v+z≤dst.eval v ∧ y.eval v+z≤dst.eval v ∧ flag.eval v<dst.eval v)
    (ax:Encodes m (x.eval v) a) (by_:Encodes m (y.eval v) b) (fg:m (flag.eval v)=bit c):
    let out:=rows 0 m ((xorCode n x y flag dst).rows v)
    agree (dst.eval v) out m ∧ Encodes out (dst.eval v) (plusIf a b c):=by
  let p:=parity (.read (x.up.plus index)) (.and (.read flag.up) (.read (y.up.plus index)))
  have done_:=NativeGraphCounter.filled n dst dst p v m le_rfl
  refine ⟨done_.1,?_⟩;intro j
  have hj:=j.isLt;apply (done_.2 j.val (by omega)).trans
  let u:=extend v j.val
  have xx:(x.up.plus index).eval u=x.eval v+j.val:=by change x.up.eval u+index.eval u=_;dsimp only [u];rw [Term.lifted,index_value]
  have yy:(y.up.plus index).eval u=y.eval v+j.val:=by change y.up.eval u+index.eval u=_;dsimp only [u];rw [Term.lifted,index_value]
  change decide (p.holds u m (dst.eval v))=_
  rw [parity_truth];simp only [Rel.holds,xx,yy,show flag.up.eval u=flag.eval v from Term.lifted ..,
    show x.eval v+j.val<dst.eval v by omega,show y.eval v+j.val<dst.eval v by omega,
    bounds.2.2,true_and,ax j,by_ j,fg,plusIf]
  rcases field_zero_or_one c with h|h
  · rw [h,if_pos rfl];change Bool.xor (decide (_=true)) (decide (false=true ∧ _))=_
    cases bit (entry a j) <;>rfl
  · rw [h,if_neg (by decide),entry_add,bit_add];change Bool.xor (decide (_=true)) (decide (true=true ∧ _))=_
    cases bit (entry a j) <;>cases bit (entry b j) <;>rfl

def bitProduct (n q a src zero select dst:Term k):Family k:=
  .seq (pushCode n q src zero dst) (xorCode n dst a select (dst.plus n))
theorem product_bit (n q a src zero select dst:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (modulus u z:Row (d+1)) (c:F)
    (size_:n.eval v=d+1) (bound:q.eval v+(d+1)≤dst.eval v ∧ src.eval v+(d+1)≤dst.eval v ∧
       a.eval v+(d+1)≤dst.eval v ∧ zero.eval v<dst.eval v ∧ select.eval v<dst.eval v)
    (mod_:Encodes m (q.eval v) modulus) (reg:Encodes m (src.eval v) z) (factor:Encodes m (a.eval v) u)
    (isZero_:m (zero.eval v)=false) (pick:m (select.eval v)=bit c):
    let out:=rows 0 m ((bitProduct n q a src zero select dst).rows v)
    agree (dst.eval v) out m ∧ Encodes out (dst.eval v+(d+1)) (plusIf (push modulus z 0) u c):=by
  let mid:=rows 0 m ((pushCode n q src zero dst).rows v)
  have first:=push_written n q src zero dst v m modulus z 0 size_ ⟨bound.1,bound.2.1,bound.2.2.2.1⟩ mod_ reg isZero_
  have high:(dst.plus n).eval v=dst.eval v+(d+1):=by change dst.eval v+n.eval v=_;rw [size_]
  have old:Encodes mid (a.eval v) u:=fun j=>(first.1 _ (by have h:=j.isLt;omega)).trans (factor j)
  have choice:mid (select.eval v)=bit c:=(first.1 _ bound.2.2.2.2).trans pick
  have last:=xor_written n dst a select (dst.plus n) v mid (push modulus z 0) u c size_
    (by rw [high];omega) first.2 old choice
  simp only [bitProduct,Family.rows,rows_append]
  exact ⟨fun j hj=>(last.1 _ (by rw [high];omega)).trans (first.1 _ hj),high ▸ last.2⟩

end Paper7.NormalBarrier.BinaryModulus.Physical
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.product_bit
