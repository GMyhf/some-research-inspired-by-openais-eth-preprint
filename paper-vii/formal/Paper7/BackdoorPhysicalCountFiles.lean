import Paper7.BackdoorPhysicalCountRequest
import Paper7.BackdoorPhysicalLeafPairFile

namespace Paper7.QuadraticVerifier.BackdoorCount.Branches.State
open Explicit NativeBinary CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized CountCompiler.GateCNF
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat NativePhysicalSlots.Stream

theorem drop_header (p:ℕ):∃D:ReductionLanguages.Decider,∃o:Fin D.k,∃f:ReductionLanguages.Input→ReductionLanguages.Input,∃A e:ℕ,
    PrintsWithin D o f (fun n=>A*(n+1)^e) ∧ ∀(pre bits:List Bool),pre.length=p→f (Fields.word (pre++bits))=Fields.word bits:=by
  let N:Term 1:=.var 0;let U:=N.plus (.constant 1);let a:Term 1:=.constant p;let w:=N.minus a
  obtain ⟨D,o,f,A,e,clock,go⟩:=CircuitBlocks.Boundary.Emit.plain_plan .empty (interval a w) U N
  refine ⟨D,o,f,A,e,clock,?_⟩;intro pre bits plen
  let x:=pre++bits;let n:=x.length;let v:Fin 1→ℕ:=fun _=>n;let m:=memory x
  have len:n=p+bits.length:=by rw [←plen];exact List.length_append
  have check:=go (Fields.word x) (Nat.zero_lt_succ _)
  change Fields.bits (f (Fields.word x))=text_ (n+1) (memory (Fields.bits (Fields.word x))) n (interval a w) v at check
  rw [Fields.bits_word] at check
  have l:w.eval v=bits.length:=by change n-p=_;omega
  have z:=interval_ a w (n+1) v m n (by rw [l];omega) (by change p+w.eval v≤n;rw [l,len])
  have src:Segment x p bits:=⟨pre,[],by simp [x],plen⟩
  change text_ (n+1) m n (interval a w) v=view m p (w.eval v) at z
  rw [l,PairAppend.segment_view src] at z;exact (Fields.word_bits _).symm.trans (congrArg Fields.word (check.trans z))

theorem sum_printer:∃D:ReductionLanguages.Decider,∃o:Fin D.k,∃f:ReductionLanguages.Input→ReductionLanguages.Input,∃A e:ℕ,
    PrintsWithin D o f (fun n=>A*(n+1)^e) ∧ ∀{n r:ℕ} (L:BackdoorCount.Input n r) (B:Support n) (j val:ℕ),
      f (file L B j val)=Fields.word (BitStream.low (n+1) val []):=by
  let N:Term 3:=.var 0;let w:=wide N;let start:=sumAt N;let cap:=start.plus w
  obtain ⟨D,o,f,A,e,clock,go⟩:=physical (by decide:3≤252) .empty (interval start w) cap cap
  refine ⟨D,o,f,A,e,clock,?_⟩;intro n r L B j val;let v:Fin 3→ℕ:=![n,r,(occurrences L).length];let xs:=payload L B j val
  have on:=go v xs (show 0<(n+(n+1))+(n+1) by omega)
  have src:Data (memory xs) L B j val:=by simpa only [List.append_nil] using read_ L B j val []
  have v0:=interval_ start w (cap.eval v) v (memory xs) (cap.eval v) (show n+1≤n+(n+1)+(n+1) by omega) le_rfl
  change text_ (cap.eval v) (memory xs) (cap.eval v) (interval start w) v=view (memory xs) (n+(n+1)) (n+1) at v0
  rw [src.total] at v0;exact (Fields.word_bits _).symm.trans (congrArg Fields.word (on.trans v0))

def extended (L:BackdoorCount.Input n r) (B:Support n) (j val:ℕ) (ans:List Bool):ReductionLanguages.Input:=
  RawFamily.binarySource (by decide:3≤252) ![n,r,(occurrences L).length] (payload L B j val++ans)
def prefixed (L:BackdoorCount.Input n r) (B:Support n) (j val:ℕ):ReductionLanguages.Input:=
  Fields.word (false::Fields.bits (file L B j val))
def paired (L:BackdoorCount.Input n r) (B:Support n) (j val:ℕ) (ans:List Bool):ReductionLanguages.Input:=
  Fields.word (Counter.Tagged.pairWord ans (Fields.bits (prefixed L B j val)))

theorem upper (L:BackdoorCount.Input n r) (B:Support n) (j val:ℕ) (ans:List Bool) (short:ans.length≤n+1):
    let M:=n+r+(occurrences L).length+1;let limit:=256*M^2
    (file L B j val).1+1≤limit ∧ (prefixed L B j val).1+1≤limit ∧ (paired L B j val ans).1+1≤limit ∧ (extended L B j val ans).1+1≤limit:=by
  let xs:=payload L B j val;let s:=(occurrences L).length;let M:=n+r+s+1;let W:=256*M^2
  let d:Fin 3→ℕ:=![n,r,s]
  have text_:xs.length=n+(n+1)+(n+1)+(s*r+s*n):=by
    simp only [xs,payload,Explicit.Original.allowed,List.length_append,List.length_ofFn,BitStream.low_length,List.length_nil,Nat.add_zero,eq_size];dsimp only [s];omega
  have h3:(RawFamily.header d 3 le_rfl).length=n+r+s:=by simp only [RawFamily.header,List.length_append,List.length_replicate,List.length_nil,Nat.zero_add];rfl
  have full (bits:List Bool):(RawFamily.binarySource (by decide:3≤252) d bits).1=(n+r+s+bits.length+1)*8:=by
    change (RawFamily.file d bits).length*8=_;simp only [RawFamily.file,List.length_append,h3,List.length_map,List.length_cons,List.length_nil]
  have a:n≤M:=by dsimp [M];omega
  have b:r≤M:=by dsimp [M];omega
  have c:s≤M:=by dsimp [M];omega
  have sq:M≤M*M:=by simpa using Nat.mul_le_mul_left M (show 1≤M by dsimp [M];omega)
  have sr:=Nat.mul_le_mul c b;have sn:=Nat.mul_le_mul c a
  let f:=file L B j val;let p:=prefixed L B j val;let y:=paired L B j val ans;let x:=extended L B j val ans
  have fs:f.1=(n+r+s+xs.length+1)*8:=full xs
  have plus:p.1=f.1+1:=by change (false::Fields.bits f).length=_;simp only [List.length_cons,Fields.bits,List.length_ofFn]
  have ys:y.1=2*ans.length+1+p.1:=by
    change (Counter.Tagged.pairWord ans (Fields.bits p)).length=_;simp only [Counter.Tagged.pairWord,Fields.unary,List.length_append,List.length_replicate,List.length_cons,List.length_nil,Fields.bits,List.length_ofFn];omega
  have ext:x.1=(n+r+s+(xs.length+ans.length)+1)*8:=by change (RawFamily.binarySource _ d (xs++ans)).1=_;rw [full,List.length_append]
  change f.1+1≤256*M^2 ∧ p.1+1≤256*M^2 ∧ y.1+1≤256*M^2 ∧ x.1+1≤256*M^2;rw [pow_two];omega

end Paper7.QuadraticVerifier.BackdoorCount.Branches.State
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Branches.State.upper

