import Paper7.NormalBarrierSparseCountAccumulate
import Paper7.QuadraticVerifierPhysicalMaskIncrement
import Paper7.QuadraticVerifierPhysicalReplayCycles

noncomputable section
namespace Paper7.NormalBarrier.SparseCount
open SparseRecognition (Support)
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open QuadraticVerifier.RankReduction.Physical
def vars (w s:ℕ):Fin 2→ℕ:=![w,s]
def W:Term 2:=.var 0
def S:Term 2:=.var 1
def payload:Term 2:=W.times S
def ms:Term 2:=(Term.constant 1).plus payload
def acc:Term 2:=ms.plus S
def bits:Term 2:=W.plus (.constant 1)
def limit:Term 2:=acc.plus bits
def step:Family 2:=.seq (prepareFull W S ms (.constant 1) acc bits limit) (Walsh.advanceMask S ms limit)

def atMask (w s:ℕ):=1+w*s
def atSum (w s:ℕ):=atMask w s+s
def endState (w s:ℕ):=atSum w s+(w+1)
theorem located (w s:ℕ):
    ms.eval (vars w s)=atMask w s ∧ acc.eval (vars w s)=atSum w s ∧
    bits.eval (vars w s)=w+1 ∧ limit.eval (vars w s)=endState w s:=by
  have p:payload.eval (vars w s)=w*s:=Term.times_value .. 
  exact ⟨congrArg (1+·) p,congrArg (·+s) (congrArg (1+·) p),rfl,congrArg (·+(w+1)) (congrArg (·+s) (congrArg (1+·) p))⟩
structure Frame (ts:List (Support w)) (k:ℕ) (m:ℤ→Bool):Prop where
  entries:∀i:Fin ts.length,∀u:Fin w,m (1+w*i.val+u.val:ℕ)=decide (u∈ts.get i)
  mask:∀i:Fin ts.length,m (atMask w ts.length+i.val:ℕ)=k.testBit i.val
  sum_:view m (atSum w ts.length) (w+1)=encode (w+1) ((running ts k:ℤ):Word (w+1))
def data (ts:List (Support w)):=memory (false::SparseLearner.masks ts)
def history (ts:List (Support w)):=Walsh.Replay.iterateRows (step.rows (vars w ts.length)) (data ts)
theorem initial (ts:List (Support w)):Frame ts 0 (data ts):=by
  let M:=data ts;let xs:=SparseLearner.masks ts;let a:=atMask w ts.length
  have len:xs.length=w*ts.length:=(SparseLearner.masks_size ts).trans (Nat.mul_comm ..)
  have source:view M 1 xs.length=xs:=(view_split M 0 [false] xs (memory_view _)).2
  have matrix:view M 1 (SparseResidual.table ts.length (SparseLearner.atRow ts)).length=
      SparseResidual.table ts.length (SparseLearner.atRow ts):=by rw [SparseLearner.of_rows];exact source
  have blank (j:ℕ) (hj:a≤j):M (j:ℕ)=false:=by
    apply memory_blank _ _ (Or.inr ?_)
    have cmp:(false::xs).length≤j:=by change xs.length+1≤j;change 1+w*ts.length≤j at hj;omega
    exact_mod_cast cmp
  refine ⟨?_,?_,?_⟩
  · intro i u
    have src:=NativeMoment.blocks_field w ts.length 1 i.val (fun j=>LowWeight.asList (SparseLearner.atRow ts j))
      (fun _=>List.length_ofFn) M i.isLt matrix
    have col:=NativeBinary.view_field M (1+w*i.val) w (LowWeight.indicator (SparseLearner.atRow ts i.val)) src u
    change _=decide (u∈ts.get i);simpa only [SparseLearner.atRow,List.getElem?_eq_getElem i.isLt,Option.getD_some,
      LowWeight.indicator,List.get_eq_getElem] using col
  · intro i;change M (a+i.val:ℕ)=(0:ℕ).testBit i.val;rw [blank _ (Nat.le_add_right ..),Nat.zero_testBit]
  · have zero:running ts 0=0:=by simp [running]
    rw [zero,Int.cast_zero,show encode (w+1) 0=BitStream.low (w+1) 0 [] by simpa only [Nat.cast_zero] using encode_cast (w+1) 0]
    apply (low_at ..).mpr;intro i;rw [Nat.zero_testBit]
    exact blank _ (by change atMask w ts.length≤atMask w ts.length+ts.length+i.val;omega)

theorem tick (ts:List (Support w)) (j:ℕ) (m:ℤ→Bool) (h:Frame ts j m) (small:j<2^ts.length):
    let v:=vars w ts.length;let out:=rows 0 m (step.rows v)
    Frame ts (j+1) out ∧ out 0=decide (j+1=2^ts.length):=by
  let s:=ts.length;let v:=vars w s;let J:=chosen s j
  let mid:=rows 0 m ((prepareFull W S ms (.constant 1) acc bits limit).rows v)
  have loc:=located w s
  have av:acc.eval v=atSum w s:=loc.2.1
  have mv:ms.eval v=atMask w s:=loc.1
  have lv:bits.eval v=w+1:=loc.2.2.1
  have hv:limit.eval v=endState w s:=loc.2.2.2
  have range:acc.eval v+bits.eval v≤limit.eval v:=le_rfl
  have saved:Record ts J m 1 (ms.eval v) (limit.eval v):=by
    rw [mv,hv];refine ⟨?_,?_,?_,h.entries⟩
    · change atMask w s+s≤atMask w s+s+(w+1);omega
    · change 1+w*s≤1+w*s+s+(w+1);omega
    · intro i;rw [h.mask];change j.testBit i.val=decide (i∈chosen s j);simp [chosen]
  have sum_:=sumWritten W S ms (.constant 1) acc bits limit v m ts J rfl rfl range saved (running ts j)
    (by rw [av,lv];exact h.sum_)
  have mask:Walsh.Mask mid (limit.eval v) (ms.eval v) (Walsh.character s j):=by
    intro i;have hi:=i.isLt
    have below:ms.eval v+i.val<acc.eval v:=by rw [mv,av];change atMask w s+i.val<atMask w s+s;omega
    refine ⟨by change _<acc.eval v+bits.eval v;omega,?_⟩
    rw [Walsh.character_bit];apply (sum_.1 _ below).trans;rw [mv];exact h.mask i
  have inc:=Walsh.incremented S ms limit v mid s j rfl small
    (by rw [mv];change 0<1+w*s;omega) (by rw [mv,hv];change atMask w s+s≤atMask w s+s+(w+1);omega) mask
  simp only [step,Family.rows,rows_append]
  refine ⟨⟨?_,?_,?_⟩,inc.1⟩
  · intro i u;have hi:=Nat.mul_le_mul_left w (Nat.succ_le_of_lt i.isLt);rw [Nat.mul_succ] at hi;have ui:=u.isLt
    have left:1+w*i.val+u.val<ms.eval v:=by rw [mv];change _<1+w*s;change w*i.val+w≤w*s at hi;omega
    have before:1+w*i.val+u.val<acc.eval v:=by rw [av];rw [mv] at left;unfold atSum;omega
    exact (inc.2.2 _ (by change _<acc.eval v+bits.eval v;omega) (by omega) (Or.inl left)).trans
      ((sum_.1 _ before).trans (h.entries i u))
  · intro i;rw [←mv];exact (inc.2.1 i).2.trans (Walsh.character_bit s (j+1) i)
  · have whole:view (rows 0 mid ((Walsh.advanceMask S ms limit).rows v)) (acc.eval v) (bits.eval v)=view mid (acc.eval v) (bits.eval v):=by
      rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext i
      have n:=i.isLt
      have bound:acc.eval v+i.val<limit.eval v:=by change _<acc.eval v+bits.eval v;omega
      exact inc.2.2 _ bound (by rw [av];unfold atSum atMask;omega) (Or.inr (by rw [mv,av];unfold atSum;omega))
    rw [av,lv] at whole
    apply whole.trans
    have val:=sum_.2;rw [av,lv] at val
    exact val.trans (by rw [next];rfl)

end Paper7.NormalBarrier.SparseCount
#print axioms Paper7.NormalBarrier.SparseCount.initial
#print axioms Paper7.NormalBarrier.SparseCount.tick
