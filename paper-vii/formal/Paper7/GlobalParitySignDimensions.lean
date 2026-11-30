import Paper7.GlobalParityPaddedFile

/-! Recover the original padded host size and its exact copy count from
the length of the actual physical pin word. The public header is not
supplied separately, and all candidate sizes are billed. -/
namespace Paper7.GlobalParitySignDimensions
open WordSimulation WordSimulation.Bitonic.PublicTrace MultiTape CounterCode.Stmt.Emitter CounterCode.Stmt.Emitter.Public
open DNNF.Explicit.PinnedFile GlobalParityPrintedPadding
def copies (d:ℕ):=(Nat.clog 2 (d+2))^2
def length_ (d:ℕ):=d*d*(copies d+1)
theorem strict:StrictMono length_:=by
  intro a b ab
  have mc:copies a≤copies b:=Nat.pow_le_pow_left (Nat.clog_mono_right 2 (Nat.add_le_add_right ab.le 2)) _
  have sq:a*a<b*b:=Nat.mul_self_lt_mul_self_iff.mpr ab
  exact (Nat.mul_lt_mul_of_pos_right sq (Nat.succ_pos _)).trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_right mc 1))
theorem fits (d:ℕ):d<length_ d+1:=by
  have e:d≤d*d:=by cases d with | zero=>rfl | succ d=>exact Nat.le_mul_of_pos_right _ (Nat.succ_pos d)
  exact Nat.lt_succ_of_le (e.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
theorem padded (d:ℕ):copies (size d)=(q d)^2:=by rw [copies,(parameters d).2.1,Nat.clog_pow];decide
def candidate (D Q:Term k):Term k:=(D.times D).times ((Q.times Q).plus (.constant 1))
theorem candidate_ (D Q:Term k) (v:Fin k→ℕ):
    (candidate D Q).eval v=D.eval v*D.eval v*(Q.eval v*Q.eval v+1):=by
  rw [candidate,Term.times_value,Term.times_value];change _*(((Q.times Q).eval v)+1)=_;rw [Term.times_value]
def unique (L:Term k) (p:ReadPlan (k+2)):ReadPlan k:=.each_ (L.plus (.constant 1))
  (GlobalParityDimensionPlan.measure ((idx k).plus (.constant 2)) (.when_ (.eq (candidate (idx k).up (idx _)) L.up.up) p .none_))
where idx (d:ℕ):Term (d+1):=index
theorem exact_ (L:Term k) (p:ReadPlan (k+2)) (v:Fin k→ℕ) (m:ℤ→Bool) (size_:L.eval v=length_ d):
    (unique L p).bits v m=p.bits (extend (extend v d) (Nat.clog 2 (d+2))) m:=by
  classical
  rw [unique,each_bits];simp only [unique.idx];change (List.range (L.eval v+1)).flatMap _=_
  rw [size_]
  calc
    _=(List.range (length_ d+1)).flatMap (fun i=>if i=d then p.bits (extend (extend v i) (Nat.clog 2 (i+2))) m else []):=by
      apply List.flatMap_congr;intro i _
      let q:=Nat.clog 2 (i+2);let z:=extend (extend v i) q
      have bound:0 < ((index (k:=k)).plus (.constant 2)).eval (extend v i):=by change 0 < index.eval (extend v i)+2;omega
      rw [GlobalParityDimensionPlan.measured ((index (k:=k)).plus (.constant 2)) _ (extend v i) m bound]
      have ix:((index (k:=k)).plus (.constant 2)).eval (extend v i)=i+2:=congrArg (·+2) (index_value v i)
      rw [ix]
      rw [selected]
      have test:(candidate (index (k:=k)).up index).eval z=length_ i:=by
        rw [candidate_,Term.lifted,index_value,index_value];simp [length_,copies,q,pow_two]
      by_cases hit:i=d
      · have yes:(Test.eq (candidate (index (k:=k)).up index) L.up.up).holds z:=by change (candidate _ _).eval z=L.up.up.eval z;rw [test,Term.lifted,Term.lifted,size_,hit]
        rw [if_pos yes,if_pos hit]
      · have no:¬(Test.eq (candidate (index (k:=k)).up index) L.up.up).holds z:=by
          change (candidate _ _).eval z≠L.up.up.eval z;rw [test,Term.lifted,Term.lifted,size_];exact fun h=>hit (strict.injective h)
        rw [if_neg no,if_neg hit];rfl
    _=_:=one_at _ d (fits d) _
#print axioms exact_
end Paper7.GlobalParitySignDimensions

