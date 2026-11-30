import Paper7.NormalBarrierTracePhysicalProductBit
import Paper7.NormalBarrierTracePhysicalHorner

/-! Shift-and-add modular multiplication on two actual binary coefficient
blocks, read from their original RAM cells. Each digit performs a physical
high-carry test and a conditional XOR of the multiplicand. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical
open QuadraticVerifier QuotientRecovery.BinaryBasis RankReduction.Tape
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

def productPrefix (modulus a r:Row (d+1)) (f:ℕ→F):ℕ→Row (d+1)
  | 0=>r
  | j+1=>plusIf (push modulus (productPrefix modulus a r f j) 0) a (f j)
def registers (base n i:Term k):=slot base (n.plus n) i
def productBody (n q a data count zero base:Term k):Family (k+1):=
  let acc:=registers base.up n.up index
  bitProduct n.up q.up a.up acc zero.up (lastAddress data.up count.up index) (acc.plus n.up)
def productWord (n q a data count zero base:Term k):Family k:=
  .each count (productBody n q a data count zero base)

theorem product_written (n q a data count zero base:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (modulus u r:Row (d+1)) (bits:Fin w→F)
    (size_:n.eval v=d+1) (number:count.eval v=w)
    (space:q.eval v+(d+1)≤base.eval v ∧ a.eval v+(d+1)≤base.eval v ∧ data.eval v+w≤base.eval v ∧ zero.eval v<base.eval v)
    (coeffs:Encodes m (q.eval v) modulus) (factor:Encodes m (a.eval v) u)
    (input:∀i:Fin w,m (data.eval v+i.val:ℕ)=bit (bits i)) (low:m (zero.eval v)=false) (start:Encodes m (base.eval v) r):
    let end_:=rows 0 m ((productWord n q a data count zero base).rows v)
    agree (base.eval v) end_ m ∧ Encodes end_ (base.eval v+((d+1)+(d+1))*w) (productPrefix modulus u r (indexed bits) w):=by
  let I:=fun j:ℕ=>base.eval v+((d+1)+(d+1))*j
  let body:=productBody n q a data count zero base
  let inv:=fun (j:ℕ) (z:ℤ→Bool)=>agree (base.eval v) z m ∧ Encodes z (I j) (productPrefix modulus u r (indexed bits) j)
  have init:inv 0 m:=⟨fun _ _=>rfl,by simpa only [I,Nat.mul_zero,Nat.add_zero,productPrefix] using start⟩
  have step_ (j:ℕ) (hj:j<count.eval v) (z:ℤ→Bool) (cur:inv j z):inv (j+1) (rows 0 z (body.rows (extend v j))):=by
    let t:=extend v j;let acc:=registers base.up n.up index
    let choose:=lastAddress data.up count.up index;let ix:Fin w:=⟨w-1-j,by omega⟩
    have sz:n.up.eval t=d+1:=by dsimp only [t];rw [Term.lifted,size_]
    have qt:q.up.eval t=q.eval v:=Term.lifted ..
    have atA:a.up.eval t=a.eval v:=Term.lifted ..
    have at0:zero.up.eval t=zero.eval v:=Term.lifted ..
    have loc:acc.eval t=I j:=by
      change base.up.eval t+((n.up.plus n.up).times index).eval t=_
      rw [Term.times_value];change base.up.eval t+(n.up.eval t+n.up.eval t)*index.eval t=_
      rw [Term.lifted,sz,show index.eval t=j from index_value ..]
    have chosen:choose.eval t=data.eval v+ix.val:=by
      change data.up.eval t+(count.up.eval t-1-index.eval t)=_
      dsimp only [t];rw [Term.lifted,Term.lifted,index_value,number]
    have dst:(acc.plus n.up).eval t=I j+(d+1):=by change acc.eval t+n.up.eval t=_;rw [loc,sz]
    have next_:I j+(d+1)+(d+1)=I (j+1):=by unfold I;rw [Nat.mul_succ];omega
    have base_:base.eval v≤I j:=Nat.le_add_right ..
    have old (a0:ℕ) (x:Row (d+1)) (fits:a0+(d+1)≤base.eval v) (enc:Encodes m a0 x):Encodes z a0 x:=
      fun i=>(cur.1 _ (by have h:=i.isLt;omega)).trans (enc i)
    have pick:z (choose.eval t)=bit (indexed bits j):=by
      rw [chosen];apply (cur.1 _ (by have h:=ix.isLt;omega)).trans
      simpa only [indexed,dif_pos (show j<w from number ▸ hj),ix] using input ix
    have actual:=product_bit n.up q.up a.up acc zero.up choose (acc.plus n.up) t z modulus u
      (productPrefix modulus u r (indexed bits) j) (indexed bits j) sz
      (by rw [qt,atA,loc,chosen,at0,dst];have h:=ix.isLt;omega)
      (qt ▸ old _ _ space.1 coeffs) (loc ▸ cur.2) (atA ▸ old _ _ space.2.1 factor)
      (at0 ▸ (cur.1 _ space.2.2.2).trans low) pick
    refine ⟨fun k hk=>(actual.1 _ (dst ▸ hk.trans_le (base_.trans (Nat.le_add_right ..)))).trans (cur.1 _ hk),?_⟩
    rw [dst,next_] at actual
    exact actual.2
  have done_:=NativeGraphCounter.folded body count v m inv init step_
  change inv w (rows 0 m ((Family.each count body).rows v))
  exact Eq.mp (congrArg (fun j=>inv j (rows 0 m ((Family.each count body).rows v))) number) done_

end Paper7.NormalBarrier.BinaryModulus.Physical
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.product_written
