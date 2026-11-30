import Paper7.PermissionFixedGateChoice
import Paper7.PermissionBareRecordRelation
import Paper7.AlgebraPermissionExposedRowLocation

/-! One actual Boolean row at an interpreter step. It inspects the
decoded selector bank, ordinary data suffix and earlier output bits. -/
namespace Paper7.PermissionFixedGateRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter BooleanTree
open PermissionBareRecordRelation CircuitLanguages.Preparation.ResidueVerdict
def arg (_s a:Term d):=a.up.plus ((Term.constant 2).plus index)
def dataAt (a:Term d):=a.up.plus index
def codeAt (s a:Term d):=a.up.up.plus (((Term.constant 2).plus s.up.up).plus
  ((index.up.times s.up.up).plus index))
def predAt (r k j:Term d):=r.plus ((k.minus (.constant 1)).minus j)
def body (s k flags input regs:Term d):Rel d:=
  .or (.read (flags.plus (.constant 1)))
    (.or (.ex s (.and (.read (arg s flags)) (.read (dataAt input))))
      (.ex k (.ex k.up (.and (.read (codeAt s flags))
        (.not (.and (.read (predAt regs.up.up k.up.up index.up)) (.read (predAt regs.up.up k.up.up index))))))))
theorem gate_value (s k flags input regs:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (end_:ℕ)
    (hk:k.eval v≤s.eval v) (q:ℕ) (sized:2+s.eval v+s.eval v*s.eval v≤q)
    (fence:flags.eval v+q≤end_) (inData:input.eval v+s.eval v≤end_) (previous:regs.eval v+k.eval v≤end_)
    (flag:ℕ→Bool) (data_:Fin (s.eval v)→Bool) (r:Fin (k.eval v)→Bool)
    (bits:∀c<q,m (flags.eval v+c:ℕ)=flag c)
    (input_:∀i:Fin (s.eval v),m (input.eval v+i.val:ℕ)=data_ i)
    (rs:∀j:Fin (k.eval v),m (regs.eval v+(k.eval v-1-j.val):ℕ)=r j):
    (body s k flags input regs).holds v m end_ ↔ PermissionFixedGateChoice.choice (s.eval v) (k.eval v) flag data_ r:=by
  let S:=s.eval v;let K:=k.eval v;let A:=flags.eval v;let D:=input.eval v;let R:=regs.eval v
  have hit (c:ℕ) (hc:c<q):A+c<end_ ∧ m (A+c:ℕ)=true ↔ flag c=true:=by
    rw [bits _ hc];exact and_iff_right (by change flags.eval v+c<end_;omega)
  have inputHit (i:Fin S):D+i.val<end_ ∧ m (D+i.val:ℕ)=true ↔ data_ i=true:=by
    rw [input_];exact and_iff_right (by have:=i.isLt;change input.eval v+i.val<end_;omega)
  have regHit (i:Fin K):R+(K-1-i.val)<end_ ∧ m (R+(K-1-i.val):ℕ)=true ↔ r i=true:=by
    rw [rs];exact and_iff_right (by have:=i.isLt;change regs.eval v+(K-1-i.val)<end_;omega)
  have in_ (j:ℕ) (hj:j<S):
      (Rel.and (.read (arg s flags)) (.read (dataAt input))).holds (extend v j) m end_ ↔
      flag (2+j)=true ∧ data_ ⟨j,hj⟩=true:=by
    simp only [Rel.holds,arg,dataAt,Term.plus,Term.eval,Bin.eval,Term.lifted,index_value]
    exact and_congr (hit _ (by dsimp [S] at hj;omega)) (inputHit ⟨j,hj⟩)
  have pair_ (i j:ℕ) (hi:i<K) (hj:j<K):
      (Rel.and (.read (codeAt s flags)) (.not (.and (.read (predAt regs.up.up k.up.up index.up))
        (.read (predAt regs.up.up k.up.up index))))).holds (extend (extend v i) j) m end_ ↔
      flag (2+S+i*S+j)=true ∧ ¬(r ⟨i,hi⟩=true ∧ r ⟨j,hj⟩=true):=by
    have cmp: (i+1)*S≤S*S:=Nat.mul_le_mul_right S (by change i+1≤s.eval v;omega)
    rw [Nat.succ_mul] at cmp
    have cost:2+S+i*S+j<q:=by change 2+S+S*S≤q at sized;omega
    simp only [Rel.holds,codeAt,predAt,Term.plus,Term.minus,Term.times_value,Term.eval,Bin.eval,Term.lifted,index_value]
    have ev:=and_congr (hit _ cost) (not_congr (and_congr (regHit ⟨i,hi⟩) (regHit ⟨j,hj⟩)))
    simpa only [Nat.add_assoc] using ev
  have constant_:flags.eval v+1<end_ ∧ m (flags.eval v+1:ℕ)=true ↔ flag 1=true:=hit 1 (by omega)
  unfold PermissionFixedGateChoice.choice
  change ((flags.eval v+1<end_ ∧ m (flags.eval v+1:ℕ)=true) ∨ (∃j<s.eval v,_) ∨ ∃i<k.eval v,∃j<k.up.eval (extend v i),_) ↔ _
  rw [constant_];apply or_congr_right
  apply or_congr
  · exact ⟨fun ⟨j,hj,ok⟩=>⟨⟨j,hj⟩,(in_ j hj).mp ok⟩,fun ⟨j,ok⟩=>⟨j.val,j.isLt,(in_ j.val j.isLt).mpr ok⟩⟩
  · simp only [Term.lifted]
    exact ⟨fun ⟨i,hi,j,hj,ok⟩=>⟨⟨i,hi⟩,⟨j,hj⟩,(pair_ i j hi hj).mp ok⟩,
      fun ⟨i,j,ok⟩=>⟨i.val,i.isLt,j.val,j.isLt,(pair_ _ _ i.isLt j.isLt).mpr ok⟩⟩

#print axioms gate_value
end Paper7.PermissionFixedGateRelation
