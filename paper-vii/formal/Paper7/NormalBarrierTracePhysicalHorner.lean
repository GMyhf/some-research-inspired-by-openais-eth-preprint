import Paper7.NormalBarrierTracePhysicalPush
import Paper7.NormalBarrierBinaryModulusTrial

noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical
open QuadraticVerifier QuotientRecovery.BinaryBasis RankReduction.Tape
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
def indexed (v:Fin n→F) (j:ℕ):F:=if h:j<n then v ⟨n-1-j,by omega⟩ else 0
def consumed (modulus:Row (d+1)) (r:Row (d+1)) (v:ℕ→F):ℕ→Row (d+1)
  | 0=>r
  | j+1=>push modulus (consumed modulus r v j) (v j)
theorem prefix_eq (m r:Row (d+1)) (x y:ℕ→F) (j:ℕ) (eq:∀i<j,x i=y i):
    consumed m r x j=consumed m r y j:=by
  induction j with
  | zero=>rfl
  | succ j ih=>rw [consumed,consumed,eq j (by omega),ih (fun i hi=>eq _ (by omega))]
theorem full_word (m r:Row (d+1)) (n:ℕ) (x:Fin n→F):
    consumed m r (indexed x) n=(runBits m n x r).1:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have early (i:ℕ) (hi:i<n):indexed x i=indexed (x∘Fin.succ) i:=by
      simp only [indexed,dif_pos hi,dif_pos (by omega:i<n+1),Function.comp_apply]
      congr 1;apply Fin.ext;change n+1-1-i=(n-1-i)+1;omega
    have last:indexed x n=x 0:=by simp [indexed]
    rw [consumed,last,prefix_eq m r _ _ n early,ih]
    rfl
def slot (b L j:Term k):=b.plus (L.times j)
def lastAddress (a L i:Term k):=a.plus ((L.minus (.constant 1)).minus i)
def horner (n q data count base:Term k):Family k:=
  .each count (pushCode n.up q.up (slot base.up n.up index) (lastAddress data.up count.up index)
    (slot base.up n.up (index.plus (.constant 1))))
theorem horner_value (n q a count base:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (modulus r:Row (d+1)) (xs:Fin k'→F)
    (size_:n.eval v=d+1) (number:count.eval v=k') (qroom:q.eval v+(d+1)≤base.eval v) (room:a.eval v+k'≤base.eval v)
    (given:Encodes m (q.eval v) modulus) (digits:∀j:Fin k',m (a.eval v+j.val:ℕ)=bit (xs j))
    (start:Encodes m (base.eval v) r):
    let out:=rows 0 m ((horner n q a count base).rows v)
    agree (base.eval v) out m ∧ Encodes out (base.eval v+(d+1)*k') (runBits modulus k' xs r).1:=by
  let I:=fun j:ℕ=>base.eval v+(d+1)*j
  let body:=pushCode n.up q.up (slot base.up n.up index) (lastAddress a.up count.up index)
    (slot base.up n.up (index.plus (.constant 1)))
  let inv:=fun (j:ℕ) (z:ℤ→Bool)=>agree (base.eval v) z m ∧ Encodes z (I j) (consumed modulus r (indexed xs) j)
  have ini:inv 0 m:=⟨fun _ _=>rfl,by simpa only [I,Nat.mul_zero,Nat.add_zero,consumed] using start⟩
  have each_ (j:ℕ) (small:j<count.eval v) (z:ℤ→Bool) (cur:inv j z):inv (j+1) (rows 0 z (body.rows (extend v j))):=by
    let u:=extend v j;have hj:j<k':=number ▸ small
    let i:Fin k':=⟨k'-1-j,by omega⟩
    have N:n.up.eval u=d+1:=by dsimp [u];rw [Term.lifted,size_]
    have Q:q.up.eval u=q.eval v:=Term.lifted ..
    have X:(slot base.up n.up index).eval u=I j:=by
      change base.up.eval u+(n.up.times index).eval u=_;rw [Term.times_value,N,index_value];congr 1;exact Term.lifted ..
    have dst:(slot base.up n.up (index.plus (.constant 1))).eval u=I (j+1):=by
      change base.up.eval u+(n.up.times (index.plus (.constant 1))).eval u=_
      rw [Term.times_value,N];change base.up.eval u+(d+1)*(index.eval u+1)=_;rw [index_value];congr 1;exact Term.lifted ..
    have low:(lastAddress a.up count.up index).eval u=a.eval v+i.val:=by
      change a.up.eval u+(count.up.eval u-1-index.eval u)=_
      dsimp only [u];rw [Term.lifted,Term.lifted,index_value,number]
    have reach:I j+(d+1)=I (j+1):=by simp [I,Nat.mul_succ,Nat.add_assoc]
    have first:base.eval v≤I j:=Nat.le_add_right ..
    have end_:base.eval v≤I (j+1):=Nat.le_add_right ..
    have old:Encodes z (q.eval v) modulus:=fun p=>(cur.1 _ (by have h:=p.isLt;omega)).trans (given p)
    have byte:a.eval v+i.val<base.eval v:=by have h:=i.isLt;omega
    have given_:z (a.eval v+i.val:ℕ)=bit (indexed xs j):=(cur.1 _ byte).trans (by simpa only [indexed,dif_pos hj,i] using digits i)
    have actual:=push_written n.up q.up (slot base.up n.up index) (lastAddress a.up count.up index)
      (slot base.up n.up (index.plus (.constant 1))) u z modulus (consumed modulus r (indexed xs) j) (indexed xs j) N
      (by rw [Q,X,dst,low];exact ⟨qroom.trans end_,reach.le,byte.trans_le end_⟩)
      (Q ▸ old) (X ▸ cur.2) (low ▸ given_)
    exact ⟨fun p hp=>(actual.1 p (dst ▸ hp.trans_le end_)).trans (cur.1 p hp),dst ▸ actual.2⟩
  have result:=NativeGraphCounter.folded body count v m inv ini each_
  change agree _ _ _ ∧ Encodes _ (I k') (runBits modulus k' xs r).1
  rw [←full_word]
  change inv k' (rows 0 m ((Family.each count body).rows v))
  exact Eq.mp (congrArg (fun j=>inv j (rows 0 m ((Family.each count body).rows v))) number) result

end Paper7.NormalBarrier.BinaryModulus.Physical
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.horner_value
