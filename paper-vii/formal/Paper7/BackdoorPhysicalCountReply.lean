import Paper7.BackdoorPhysicalCountState

namespace Paper7.QuadraticVerifier.BackdoorCount.Branches.State
open NativeBinary CircuitLanguages.Preparation CountCompiler.GateCNF
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

theorem appended (head_:List Bool) (w d amount:ℕ) (fits:amount<2^d):
    let more:=BitStream.low d amount [];view (memory (head_++more)) head_.length w=BitStream.low w amount []:=by
  let more:=BitStream.low d amount [];let m:=memory (head_++more)
  have len:more.length=d:=by simp [more,BitStream.low_length]
  have segment:Segment (head_++more) head_.length more:=⟨head_,[],by simp,rfl⟩
  change view m head_.length w=BitStream.low w amount []
  rw [view_ofFn,low_digits];apply congrArg List.ofFn;funext j
  by_cases h:j.val<d
  · have a:=PairAppend.segment_view segment;rw [len] at a
    change view m head_.length d=BitStream.low d amount [] at a
    rw [view_ofFn,low_digits,List.ofFn_inj] at a
    exact congrFun a ⟨j.val,h⟩
  · have lo:2^d≤2^j.val:=Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)
    have null:=Nat.testBit_lt_two_pow (fits.trans_le lo)
    rw [null];apply memory_blank;right
    have pos:head_.length+more.length≤head_.length+j.val:=by omega
    simpa only [List.length_append,Nat.cast_add] using (show ((head_.length+more.length:ℕ):ℤ)≤((head_.length+j.val:ℕ):ℤ) by exact_mod_cast pos)

theorem blank_after (xs:List Bool) (a w:ℕ) (room:xs.length≤a):
    view (memory xs) a w=BitStream.low w 0 []:=by
  rw [view_ofFn,low_digits];apply congrArg List.ofFn;funext i
  rw [Nat.zero_testBit];apply memory_blank;right;exact_mod_cast (room.trans (Nat.le_add_right a i.val))

def scratch0 (N R S:Term k):Term k:=(size N R S).plus (wide N)
def newTotal (N R S:Term k):Term k:=(scratch0 N R S).plus (wide N)
def cursor (N R S:Term k):Term k:=(newTotal N R S).plus (wide N)
def table (N R S:Term k):Term k:=(cursor N R S).plus (wide N)
def advance (N R S:Term k):Family k:=
  let a:=size N R S;let w:=wide N;let tot:=newTotal N R S;let pos:=cursor N R S;let scratch:=table N R S
  .seq (addTemplate w (sumAt N) a tot scratch false)
    (addTemplate w N (scratch0 N R S) pos scratch true)

theorem added (N R S:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (j sum x:ℕ)
    (readPos:view m (N.eval v) ((wide N).eval v)=BitStream.low ((wide N).eval v) j [])
    (readSum:view m ((sumAt N).eval v) ((wide N).eval v)=BitStream.low ((wide N).eval v) sum [])
    (readAnswer:view m ((size N R S).eval v) ((wide N).eval v)=BitStream.low ((wide N).eval v) x [])
    (zero:view m ((scratch0 N R S).eval v) ((wide N).eval v)=BitStream.low ((wide N).eval v) 0 []):
    let t:=newTotal N R S;let pos:=cursor N R S;let w:=(wide N).eval v;let out:=rows 0 m ((advance N R S).rows v)
    view out (t.eval v) w=BitStream.low w (sum+x) [] ∧ view out (pos.eval v) w=BitStream.low w (j+1) [] ∧ agree (t.eval v) out m:=by
  let w:=(wide N).eval v;let nb:=N.eval v;let source:=(size N R S).eval v;let a:=(sumAt N).eval v
  let zeroAddr:=(scratch0 N R S).eval v;let tot:=(newTotal N R S).eval v;let cur:=(cursor N R S).eval v;let tmp:=(table N R S).eval v
  have sum_a:a=nb+w:=rfl
  have source_a:source=a+w+(area N R S).eval v:=rfl
  have zpos:zeroAddr=source+w:=rfl;have tpos:tot=zeroAddr+w:=rfl;have cpos:cur=tot+w:=rfl;have spos:tmp=cur+w:=rfl
  let f:=addRows w a source tot tmp false;let m1:=rows 0 m f;let inc:=addRows w nb zeroAddr cur tmp true;let m2:=rows 0 m1 inc
  have paid:=add_value w a source tot tmp sum x m false (by omega) (by omega) (by omega) readSum readAnswer
  have keep:agree tot m1 m:=add_old w a source tot tmp m false (by omega) (by omega) (by omega)
  have p_:view m1 nb w=BitStream.low w j []:=(RankReduction.Physical.GateQueries.view_stable nb w tot m m1 keep (by omega)).trans readPos
  have z_:view m1 zeroAddr w=BitStream.low w 0 []:=(RankReduction.Physical.GateQueries.view_stable zeroAddr w tot m m1 keep (by omega)).trans zero
  have tick:=add_value w nb zeroAddr cur tmp j 0 m1 true (by omega) (by omega) (by omega) p_ z_
  have keep':agree cur m2 m1:=add_old w nb zeroAddr cur tmp m1 true (by omega) (by omega) (by omega)
  have sum_:view m2 tot w=view m1 tot w:=RankReduction.Physical.GateQueries.view_stable tot w cur m1 m2 keep' (by omega)
  simp only [advance,Family.rows,rows_append,add_template]
  change view m2 tot w=_ ∧ view m2 cur w=_ ∧ agree tot m2 m
  refine ⟨sum_.trans (by simpa only [BitStream.digit,Nat.add_zero] using paid),?_,fun i hi=>(keep' i (by omega)).trans (keep i hi)⟩
  simpa only [BitStream.digit,Nat.add_zero] using tick

end Paper7.QuadraticVerifier.BackdoorCount.Branches.State
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Branches.State.added

