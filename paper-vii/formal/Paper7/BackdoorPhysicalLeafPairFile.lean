import Paper7.BackdoorPhysicalLeafPairHeader

namespace Paper7.QuadraticVerifier.BackdoorCount.PairAppend
open NativeBinary CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages
open CountCompiler.GateCNF Counter WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareRecordRelation PermissionBarePhysicalField NativePhysicalSlots.Stream Interpreter Flat

def fields (ans pos:Term k) (prefixWidth:ℕ):Term k:=
  ((ans.plus (.constant 1)).plus pos).plus (.constant prefixWidth)
def transaction (hk:h≤252) (prefixWidth:ℕ) (N:Term k):Plan k:=
  let a:Term (k+1):=index;let start:=fields a a prefixWidth
  let coreBytes:=(N.up.minus start).minus (.constant 8)
  let code:=fun b=>NativeGraphFrame.bytes hk (.payload b)
  select_ (header a) (.seq (interval start coreBytes) (.seq (expand code (interval (a.plus (.constant 1)) a))
    (literal (NativeGraphFrame.bytes hk .end_))))

theorem text_value (hk:h≤252) (dims:Fin h→ℕ) (xs ans leader:List Bool) (N:Term k) (v:Fin k→ℕ)
    (nv:N.eval v=(Tagged.pairWord ans (leader++Fields.bits (RawFamily.binarySource hk dims xs))).length):
    let x:=Tagged.pairWord ans (leader++Fields.bits (RawFamily.binarySource hk dims xs))
    text_ (x.length+1) (memory x) x.length (transaction hk leader.length N) v=Fields.bits (RawFamily.binarySource hk dims (xs++ans)):=by
  let c:=core hk dims xs;let eof:=NativeGraphFrame.bytes hk .end_;let s:=Fields.bits (RawFamily.binarySource hk dims xs)
  let x:=Tagged.pairWord ans (leader++s);let a:=ans.length;let m:=memory x;let U:=x.length+1;let y:=extend v a
  have lend:eof.length=8:=List.length_ofFn
  have sx:s=c++eof:=split_file ..
  let start:=a+1+a+leader.length
  have fin:x.length=start+c.length+8:=by simp only [x,Tagged.pairWord,Fields.unary,List.length_append,List.length_replicate,List.length_cons,List.length_nil,sx,lend,start,a];omega
  have pos:a<U:=by dsimp only [U];rw [fin];dsimp only [start];omega
  have ansLoc:Segment x (a+1) ans:=by
    refine ⟨Fields.unary a,leader++s,rfl,?_⟩;simp [Fields.unary]
  have coreLoc:Segment x start c:=by
    refine ⟨Fields.unary a++(ans++leader),eof,?_,?_⟩
    · simp only [x,Tagged.pairWord,sx,List.append_assoc,a]
    · simp only [List.length_append,Fields.unary,List.length_replicate,List.length_cons,List.length_nil];dsimp only [start,a];omega
  let j:Term (k+1):=index;let off:=fields j j leader.length;let len:=(N.up.minus off).minus (.constant 8)
  have ai:j.eval y=a:=index_value ..
  have off_:off.eval y=start:=by change j.eval y+1+j.eval y+leader.length=_;rw [ai]
  have length_:len.eval y=c.length:=by change N.up.eval y-off.eval y-8=_;rw [Term.lifted,nv,off_];change x.length-start-8=_;omega
  have one:text_ U m x.length (interval off len) y=c:=by
    rw [interval_ off len U y m x.length (by rw [length_];dsimp only [U];omega) (by rw [off_,length_];omega),off_,length_]
    exact segment_view coreLoc
  let ansAt:=j.plus (.constant 1)
  have ans_:ansAt.eval y=a+1:=congrArg (·+1) ai
  have two:text_ U m x.length (interval ansAt j) y=ans:=by
    rw [interval_ ansAt j U y m x.length (by rw [ai];omega) (by rw [ans_,ai];dsimp only [start] at fin;omega),ans_,ai]
    exact segment_view ansLoc
  let code:=fun b=>NativeGraphFrame.bytes hk (.payload b)
  let body:=Plan.seq (interval off len) (.seq (expand code (interval ansAt j)) (literal eof))
  have locate:=selected_ (header j) body U m x.length a v pos (fun i _=>by simpa only [j,index_value] using marker ans (leader++s) (extend v i) j)
  have complete_:text_ U m x.length body y=c++(ans.flatMap code++eof) :=by dsimp only [body];rw [text_,text_,expanded,one,two,literal_]
  exact locate.trans (complete_.trans (extension hk dims xs ans).symm)

theorem append_file (hk:h≤252) (p:ℕ):∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
    PrintsWithin D o f (fun N=>A*(N+1)^e) ∧ ∀(dims:Fin h→ℕ) (xs ans leader:List Bool),leader.length=p→
      f (Fields.word (Tagged.pairWord ans (leader++Fields.bits (RawFamily.binarySource hk dims xs))))=RawFamily.binarySource hk dims (xs++ans):=by
  let N:Term 1:=.var 0;let U:=N.plus (.constant 1)
  obtain ⟨D,o,f,A,e,go,res⟩:=CircuitBlocks.Boundary.Emit.plain_plan .empty (transaction hk p N) U N
  refine ⟨D,o,f,A,e,go,?_⟩;intro dims xs ans leader len
  let w:=Tagged.pairWord ans (leader++Fields.bits (RawFamily.binarySource hk dims xs));let x:=Fields.word w
  have out:=res x (Nat.zero_lt_succ _)
  change Fields.bits (f x)=text_ (w.length+1) (memory (Fields.bits x)) w.length (transaction hk p N) (fun _=>w.length) at out
  rw [show Fields.bits x=w from Fields.bits_word w,←len] at out
  have val:=out.trans (text_value hk dims xs ans leader N (fun _=>w.length) rfl)
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word val).trans (Fields.word_bits _))

end Paper7.QuadraticVerifier.BackdoorCount.PairAppend
#print axioms Paper7.QuadraticVerifier.BackdoorCount.PairAppend.append_file

