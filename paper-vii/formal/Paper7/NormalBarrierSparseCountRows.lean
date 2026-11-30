import Paper7.NormalBarrierSparseCountMasks
import Paper7.NativeGraphScoreCounter
import Paper7.NormalBarrierSparseResidualPoint

noncomputable section
namespace Paper7.NormalBarrier.SparseCount
open SparseRecognition (Support)
open LowWeight LowWeight.Physical NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open PermissionBareRecordRelation PermissionExposedCompactRank
open scoped BigOperators
attribute [local instance] Classical.propDecidable
theorem plusValue (x y:Term k) (v:Fin k→ℕ):(x.plus y).eval v=x.eval v+y.eval v:=rfl
theorem minusValue (x y:Term k) (v:Fin k→ℕ):(x.minus y).eval v=x.eval v-y.eval v:=rfl
def pick (a:Term k):Rel (k+1):=.read (a.up.plus index)
def covered (s w base mask:Term k):Rel (k+1):=
  .ex s.up (.and (.read (mask.up.up.plus index)) (.read ((base.up.up.plus (w.up.up.times index)).plus index.up)))
def Record (ts:List (Support w)) (J:Finset (Fin ts.length)) (m:ℤ→Bool) (a ms H:ℕ):Prop:=
  ms+ts.length≤H ∧ a+w*ts.length≤H ∧ (∀i:Fin ts.length,m (ms+i.val:ℕ)=decide (i∈J)) ∧
  ∀i:Fin ts.length,∀u:Fin w,m (a+w*i.val+u.val:ℕ)=decide (u∈ts.get i)

theorem rank_set (A:Finset (Fin n)) (f:ℕ→Bool) (ok:∀i:Fin n,f i.val=decide (i∈A)):rank f n=A.card:=by
  have eq:Finset.univ.filter (fun i:Fin n=>i∈A)=A:=by ext i;simp
  change PermissionExposedCountShift.count f n=A.card
  rw [PermissionExposedCountShift.count_sum,←eq];conv_rhs=>rw [Finset.card_filter]
  apply Finset.sum_congr rfl;intro i _
  by_cases hi:i∈A <;>simp [ok i,hi]

theorem chosen_at (ms:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (ts:List (Support w)) (J:Finset (Fin ts.length)) (a H:ℕ)
    (data_:Record ts J m a (ms.eval v) H) (i:Fin ts.length):
    (pick ms).holds (extend v i.val) m H ↔ i∈J:=by
  have pos:(ms.up.plus index).eval (extend v i.val)=ms.eval v+i.val:=by rw [plusValue,Term.lifted,index_value]
  simp only [pick,Rel.holds,pos,data_.2.2.1 i,decide_eq_true_eq]
  exact and_iff_right (by have q:=data_.1;have h:=i.isLt;omega)

theorem covered_at (S W a ms:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (ts:List (Support w)) (J:Finset (Fin ts.length)) (H:ℕ)
    (size_:S.eval v=ts.length) (dim:W.eval v=w) (data_:Record ts J m (a.eval v) (ms.eval v) H) (u:Fin w):
    (covered S W a ms).holds (extend v u.val) m H ↔ u∈group ts J:=by
  have one (i:ℕ):(ms.up.up.plus index).eval (extend (extend v u.val) i)=ms.eval v+i:=by
    rw [plusValue,Term.lifted,Term.lifted,index_value]
  have cell (i:ℕ):((a.up.up.plus (W.up.up.times index)).plus index.up).eval (extend (extend v u.val) i)=a.eval v+w*i+u.val:=by
    rw [plusValue,plusValue,Term.times_value,Term.lifted,Term.lifted,Term.lifted,Term.lifted,index_value,Term.lifted,index_value,dim]
  simp only [covered,Rel.holds,Term.lifted,size_,one,cell,group,Finset.mem_biUnion]
  constructor
  · rintro ⟨i,hi,⟨_,on⟩,⟨_,leaf⟩⟩;let j:Fin ts.length:=⟨i,hi⟩
    rw [data_.2.2.1 j] at on;rw [data_.2.2.2 j u] at leaf
    exact ⟨j,of_decide_eq_true on,of_decide_eq_true leaf⟩
  · rintro ⟨i,hi,leaf⟩;refine ⟨i.val,i.isLt,⟨?_,(data_.2.2.1 i).trans (decide_eq_true hi)⟩,
        ⟨?_,(data_.2.2.2 i u).trans (decide_eq_true leaf)⟩⟩
    · have h:=data_.1;have p:=i.isLt;omega
    · have h:=Nat.mul_le_mul_left w (Nat.succ_le_of_lt i.isLt);rw [Nat.mul_succ] at h
      have fit:=data_.2.1;have p:=u.isLt;omega

def widthT (b n:Term k):=b.plus (NativeGraphCounter.workspace n)
def frequencies (S W a ms H:Term k):Family k:=.seq (NativeGraphCounter.count S H H (pick ms))
  (NativeGraphCounter.count W (widthT H S) H (covered S W a ms))

theorem counted (S W a ms H:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (ts:List (Support w)) (J:Finset (Fin ts.length))
    (size_:S.eval v=ts.length) (dim:W.eval v=w) (data_:Record ts J m (a.eval v) (ms.eval v) (H.eval v)):
    let B:=(widthT H S).eval v;let out:=rows 0 m ((frequencies S W a ms H).rows v)
    agree (H.eval v) out m ∧
    (∀j≤ts.length,out (NativeGraphCounter.address (H.eval v) ts.length j)=decide (j=J.card)) ∧
    ∀j≤w,out (NativeGraphCounter.address B w j)=decide (j=(group ts J).card):=by
  let b:=widthT H S;let mid:=rows 0 m ((NativeGraphCounter.count S H H (pick ms)).rows v)
  have head:=NativeGraphCounter.counted S H H (pick ms) v m le_rfl
  have amount:=rank_set J (fun i=>decide ((pick ms).holds (extend v i) m (H.eval v)))
    (fun i=>by change decide _=decide _;apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];exact chosen_at ms v m ts J _ _ data_ i)
  have bpos:b.eval v=H.eval v+NativeGraphCounter.width ts.length:=by dsimp only [b];rw [widthT,plusValue,NativeGraphCounter.fee,size_]
  have in_:H.eval v≤b.eval v:=by omega
  have saved:Record ts J mid (a.eval v) (ms.eval v) (H.eval v):=by
    refine ⟨data_.1,data_.2.1,?_,?_⟩
    · intro i;have q:=data_.1;have p:=i.isLt
      exact (head.1 _ (by omega)).trans (data_.2.2.1 i)
    · intro i u;have q:=data_.2.1;have p:=u.isLt;have h:=Nat.mul_le_mul_left w (Nat.succ_le_of_lt i.isLt);rw [Nat.mul_succ] at h
      exact (head.1 _ (by omega)).trans (data_.2.2.2 i u)
  have tail_:=NativeGraphCounter.counted W b H (covered S W a ms) v mid in_
  have total:=rank_set (group ts J) (fun i=>decide ((covered S W a ms).holds (extend v i) mid (H.eval v)))
    (fun i=>by change decide _=decide _;apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];exact covered_at S W a ms v mid ts J _ size_ dim saved i)
  simp only [frequencies,Family.rows,rows_append]
  refine ⟨fun j hj=>(tail_.1 _ (hj.trans_le in_)).trans (head.1 _ hj),?_,?_⟩
  · intro j hj;have inTable:=NativeGraphCounter.inside (H.eval v) ts.length j hj
    have hit:=head.2 j (size_ ▸ hj);rw [size_,amount] at hit
    exact (tail_.1 _ (bpos ▸ inTable)).trans hit
  · intro j hj;have hit:=tail_.2 j (dim ▸ hj);rw [dim,total] at hit;exact hit

end Paper7.NormalBarrier.SparseCount
#print axioms Paper7.NormalBarrier.SparseCount.counted
