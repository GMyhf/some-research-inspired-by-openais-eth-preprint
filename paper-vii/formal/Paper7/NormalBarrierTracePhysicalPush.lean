import Paper7.NormalBarrierBinaryModulusTape
import Paper7.NativeGraphScoreCounter

noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical
open QuadraticVerifier QuotientRecovery.BinaryBasis RankReduction.Tape
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open PermissionBareRecordRelation
attribute [local instance] Classical.propDecidable
def Encodes (m:ℤ→Bool) (a:ℕ) (r:Row n):Prop:=∀i:Fin n,m (a+i.val:ℕ)=bit (entry r i)
def prior (x a i:Term k):Rel k:=
  let first:Rel k:=.pure_ (.eq i (.constant 0))
  .or (.and first (.read a)) (.and (.not first) (.read (x.plus (i.minus (.constant 1)))))
def parity (p q:Rel k):Rel k:=.or (.and p (.not q)) (.and (.not p) q)
def cell (n q x a i:Term k):Rel k:=
  parity (prior x a i) (.and (.read (x.plus (n.minus (.constant 1)))) (.read (q.plus i)))
def pushCode (n q x a dst:Term k):Family k:=
  NativeGraphCounter.fill n dst dst (cell n.up q.up x.up a.up index)
theorem parity_truth (p q:Rel k) (v:Fin k→ℕ) (m:ℤ→Bool) (H:ℕ):
    decide ((parity p q).holds v m H)=Bool.xor (decide (p.holds v m H)) (decide (q.holds v m H)):=by
  by_cases h:p.holds v m H <;>by_cases g:q.holds v m H <;>simp [parity,Rel.holds,h,g]
theorem prev_bit (x a i:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (H:ℕ) (r:Row (d+1)) (c:F)
    (j:Fin (d+1)) (idx:i.eval v=j.val) (lo:a.eval v<H) (fit:x.eval v+(d+1)≤H)
    (word_:Encodes m (x.eval v) r) (low:m (a.eval v)=bit c):
    decide ((prior x a i).holds v m H)=bit (entry (shift c r) j):=by
  apply Fin.cases (motive:=fun j:Fin (d+1)=>i.eval v=j.val→decide ((prior x a i).holds v m H)=bit (entry (shift c r) j)) ?_ ?_ j idx
  · intro zero;simp [prior,Rel.holds,Test.holds,zero,Term.eval,lo,low,shift,entry_packed]
  · intro u id
    have adr:(x.plus (i.minus (.constant 1))).eval v=x.eval v+u.val:=by
      change x.eval v+(i.eval v-1)=_;rw [id];simp
    have loc:x.eval v+u.val<H:=by have:=u.isLt;omega
    have prev:m (x.eval v+u.val:ℕ)=bit (entry r u.castSucc):=word_ u.castSucc
    simp only [prior,Rel.holds,Test.holds,id,Fin.val_succ,Term.eval,Nat.succ_ne_zero,false_and,true_and,
      false_or,not_false_eq_true,adr,loc,prev,shift,entry_packed,Fin.cons_succ]
    cases bit (entry r u.castSucc) <;>rfl

theorem push_written (n q x a dst:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (modulus r:Row (d+1)) (c:F)
    (size_:n.eval v=d+1) (bound:q.eval v+(d+1)≤dst.eval v ∧ x.eval v+(d+1)≤dst.eval v ∧ a.eval v<dst.eval v)
    (mod_:Encodes m (q.eval v) modulus) (word_:Encodes m (x.eval v) r) (low:m (a.eval v)=bit c):
    let out:=rows 0 m ((pushCode n q x a dst).rows v)
    agree (dst.eval v) out m ∧ Encodes out (dst.eval v) (push modulus r c):=by
  have fill:=NativeGraphCounter.filled n dst dst (cell n.up q.up x.up a.up index) v m le_rfl
  refine ⟨fill.1,?_⟩;intro j
  have got:=fill.2 j.val (by rw [size_];exact j.isLt)
  let u:=extend v j.val;let carryAt:=x.up.plus (n.up.minus (.constant 1));let coeff:=q.up.plus index
  have high:carryAt.eval u=x.eval v+d:=by
    change x.up.eval u+(n.up.eval u-1)=x.eval v+d;dsimp only [u];rw [Term.lifted,Term.lifted,size_,Nat.add_sub_cancel]
  have loc:coeff.eval u=q.eval v+j.val:=by
    change q.up.eval u+index.eval u=q.eval v+j.val;dsimp only [u];rw [Term.lifted,index_value]
  have cb:x.eval v+d<dst.eval v:=by omega
  have qb:q.eval v+j.val<dst.eval v:=by have hj:=j.isLt;omega
  have top:m (x.eval v+d:ℕ)=bit (carry r):=word_ (Fin.last d)
  have a':=prev_bit x.up a.up index u m (dst.eval v) r c j (index_value ..)
    (by simpa only [u,Term.lifted] using bound.2.2) (by simpa only [u,Term.lifted] using bound.2.1)
    (by simpa only [u,Term.lifted] using word_) (by simpa only [u,Term.lifted] using low)
  apply got.trans
  change decide ((parity (prior x.up a.up index) (.and (.read carryAt) (.read coeff))).holds u m (dst.eval v))=_
  rw [parity_truth,a']
  simp only [Rel.holds,high,loc,cb,qb,true_and,top,mod_ j,push,entry_packed,bit_add,bit_mul]
  cases bit (carry r) <;>cases bit (entry modulus j) <;>rfl

end Paper7.NormalBarrier.BinaryModulus.Physical
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.push_written
