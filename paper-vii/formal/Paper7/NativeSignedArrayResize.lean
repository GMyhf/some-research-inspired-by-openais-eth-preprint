import Paper7.NativeDfsOriginSigned
import Paper7.NativePhysicalStreamFile
import Paper7.NativeMonicHornerFile
import Paper7.NativeDfsRawFiles

/-! A fixed ordinary printer reads every coefficient at its supplied signed
width, extends its actual sign bit, and writes the entire new coefficient
array. The source is an ordinary parameter/payload file, not an oracle
for a widened integer or a table already evaluated at the target radix. -/
noncomputable section
namespace Paper7.NativeSignedArray
open NativeBinary NativeDfsControl.Files NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical

def row (k w a:Term h):Plan h:=
  times w (put (.read (NativeDfsOrigin.Signed.atBit a.up k.up index)))

theorem row_value (k w a:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (C U:ℕ) (z:ℤ)
    (small:z.natAbs<2^k.eval v)
    (raw:view m (a.eval v) (k.eval v+1)=encode _ (z:FinitePrecision.Word (k.eval v+1)))
    (room:a.eval v+(k.eval v+1)≤C) (time_:w.eval v≤U):
    text_ U m C (row k w a) v=encode (w.eval v) (z:FinitePrecision.Word (w.eval v)):=by
  let bit:=fun i:Fin (w.eval v)=>(z:FinitePrecision.Word (w.eval v)).val.testBit i.val
  have one (i:Fin (w.eval v)):
      text_ U m C (put (.read (NativeDfsOrigin.Signed.atBit a.up k.up index))) (extend v i.val)=[bit i]:=by
    have addr:(NativeDfsOrigin.Signed.atBit a.up k.up index).eval (extend v i.val)=
        a.eval v+min i.val (k.eval v):=by
      rw [NativeDfsOrigin.Signed.address,Term.lifted,Term.lifted,index_value]
    let j:Fin (k.eval v+1):=⟨min i.val (k.eval v),Nat.lt_succ_of_le (Nat.min_le_right ..)⟩
    have got:m (a.eval v+j.val:ℕ)=(z:FinitePrecision.Word (k.eval v+1)).val.testBit j.val:=
      (low_at ..).mp raw j
    have value:m (a.eval v+min i.val (k.eval v):ℕ)=bit i:=by
      change m (a.eval v+min i.val (k.eval v):ℕ)=(z:FinitePrecision.Word (w.eval v)).val.testBit i.val
      rw [got,PermissionExposedSignedDigits.extension z (k.eval v) _ i.val small i.isLt]
      by_cases h:i.val<k.eval v+1
      · simp only [if_pos h,j,Nat.min_eq_left (Nat.le_of_lt_succ h)]
      · simp only [if_neg h,j]
        rw [Nat.min_eq_right (show k.eval v ≤ i.val by omega)]
    rw [one_];congr 1;apply determined
    change (_<C ∧ m (_:ℕ)=true)↔bit i=true
    rw [addr,value]
    have bound:a.eval v+min i.val (k.eval v)<C:=by
      have:=Nat.min_le_right i.val (k.eval v);omega
    simp only [bound,true_and]
  rw [row,repeat_ _ _ _ _ _ _ time_,←List.map_coe_finRange,List.flatMap_map,encode,low_digits]
  calc (List.finRange _).flatMap _=(List.finRange _).flatMap (fun i=>[bit i]):=
         List.flatMap_congr (fun i _=>one i)
       _=_:=by rw [←List.map_eq_flatMap,←List.ofFn_eq_map]

def body (k w N:Term h):Plan h:=
  times N (row k.up w.up ((k.up.plus (.constant 1)).times index))

theorem body_value (k w N:ℕ) (c:ℕ→ℤ) (small:∀j<N,(c j).natAbs<2^k):
    let v:Fin 3→ℕ:=![k,w,N]
    text_ (k+w+N+1) (memory (NativeMonicHorner.dataFile (k+1) N c)) ((k+1)*N)
      (body (.var 0) (.var 1) (.var 2)) v=NativeMonicHorner.dataFile w N c:=by
  let v:Fin 3→ℕ:=![k,w,N]
  let xs:=NativeMonicHorner.dataFile (k+1) N c
  dsimp only
  rw [body,repeat_ _ _ _ _ _ _ (by change N≤k+w+N+1;omega)]
  apply List.flatMap_congr;intro j hj
  have hit:j<N:=List.mem_range.mp hj
  have stored:=NativeMoment.blocks_field (k+1) N 0 j
    (fun i=>encode (k+1) (c i:FinitePrecision.Word (k+1))) (fun _=>encode_length _)
    (memory xs) hit (memory_view xs)
  have r:=row_value (Term.var (k:=3) 0).up (Term.var (k:=3) 1).up
    (((Term.var (k:=3) 0).up.plus (.constant 1)).times index) (extend v j) (memory xs)
    ((k+1)*N) (k+w+N+1) (c j)
  simp only [Term.lifted,Term.times_value,Term.plus,Term.eval,Bin.eval,index_value,v,Matrix.cons_val] at r
  apply r (small j hit)
  · simpa only [Nat.zero_add] using stored
  · have h:=Nat.mul_le_mul_left (k+1) hit
    rw [Nat.mul_succ] at h;exact h
  · omega

def params (k w N:ℕ):Fin 3→ℕ:=![k,w,N]
def source (k w N:ℕ) (c:ℕ→ℤ):Input:=
  RawFamily.binarySource (by decide:3≤252) (params k w N) (NativeMonicHorner.dataFile (k+1) N c)
def room:Term 3:=(((Term.var 0).plus (.var 1)).plus (.var 2)).plus (.constant 1)
def ending:Term 3:=((Term.var 0).plus (.constant 1)).times (.var 2)

theorem ordinary:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
      PrintsWithin D o f (fun L=>A*(L+1)^e) ∧
      ∀k w N:ℕ,∀c:ℕ→ℤ,(∀j<N,(c j).natAbs<2^k)→
        Fields.bits (f (source k w N c))=NativeMonicHorner.dataFile w N c:=by
  obtain ⟨D,o,f,A,e,clk,out⟩:=physical (by decide:3≤252) .empty
    (body (.var 0) (.var 1) (.var 2)) room ending
  refine ⟨D,o,f,A,e,clk,?_⟩
  intro k w N c small
  have done_:=out (params k w N) (NativeMonicHorner.dataFile (k+1) N c)
    (show 0<room.eval (params k w N) by change 0<k+w+N+1;omega)
  apply done_.trans
  simpa only [Family.rows,Interpreter.rows,params,room,ending,Term.plus,Term.times_value,
    Term.eval,Bin.eval,Matrix.cons_val] using body_value k w N c small

theorem resize {α:Type} (src:α→List Bool) (k w N:α→ℕ) (c:α→ℕ→ℤ)
    (small:∀x j,j<N x→(c x j).natAbs<2^k x)
    (pk:Prints src (fun x=>tally (k x))) (pw:Prints src (fun x=>tally (w x)))
    (pn:Prints src (fun x=>tally (N x)))
    (data:Prints src (fun x=>NativeMonicHorner.dataFile (k x+1) (N x) (c x))):
    Prints src (fun x=>NativeMonicHorner.dataFile (w x) (N x) (c x)):=by
  have fields (j:Fin 3):Prints src (fun x=>tally (params (k x) (w x) (N x) j)):=by
    fin_cases j
    · exact pk
    · exact pw
    · exact pn
  have pre:=frame src (by decide:3≤252) (fun x=>params (k x) (w x) (N x)) _ fields data
  obtain ⟨D,o,f,A,e,clk,out⟩:=ordinary
  exact pre.raw clk (fun x=>out (k x) (w x) (N x) (c x) (small x))

end Paper7.NativeSignedArray
#print axioms Paper7.NativeSignedArray.ordinary
#print axioms Paper7.NativeSignedArray.resize
