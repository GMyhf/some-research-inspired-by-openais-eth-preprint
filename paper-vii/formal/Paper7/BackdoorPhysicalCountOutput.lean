import Paper7.BackdoorPhysicalCountStatus

namespace Paper7.QuadraticVerifier.BackdoorCount.Branches.State
open Explicit CircuitBlocks.Boundary CircuitBlocks.Boundary.Source
open NativeBinary CircuitLanguages CircuitLanguages.Preparation NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

def published (N R S:Term k):Plan k:=
  let fields_:=arguments N R S;let w:=wide N
  let body:=Plan.seq (interval (.constant 0) N) (.seq (interval (cursor N R S) w) (.seq (interval (newTotal N R S) w) (interval (dataAt N) (area N R S))))
  .seq (put (done_ N R S)) (NativeGraphFrame.frame (by decide:3≤252) (fun i=>NativeGraphFrame.unary (by decide:3≤252) i (fields_ i)) body)

theorem publication (L:BackdoorCount.Input n r) (B:Support n) (j val amount:ℕ) (N R S:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (nv:N.eval v=n) (rv:R.eval v=r) (sv:S.eval v=(occurrences L).length) (u:Updated m N R S v L B j val amount) (active:j<2^B.card):
    text_ ((limit N R S).eval v) m ((ceiling N R S).eval v) (published N R S) v=
      decide (j+1=2^B.card)::Fields.bits (file L B (j+1) (val+amount)):=by
  classical
  let s:=(occurrences L).length;let Q:=n+(n+1)+(n+1);let a:=(size N R S).eval v;let t:=(newTotal N R S).eval v
  let pos:=(cursor N R S).eval v;let bk:=(table N R S).eval v;let U:=(limit N R S).eval v;let C:=(ceiling N R S).eval v
  let W:=wide N;let G:=area N R S
  have gd:G.eval v=(equations L).length:=by change (S.times R).eval v+(S.times N).eval v=_;rw [Term.times_value,Term.times_value,nv,rv,sv,eq_size]
  have wd:W.eval v=n+1:=congrArg (·+1) nv
  have qd:(dataAt N).eval v=Q:=by change N.eval v+(N.eval v+1)+(N.eval v+1)=_;rw [nv]
  have aa:a=Q+(equations L).length:=by change (dataAt N).eval v+G.eval v=_;rw [qd,gd]
  have tar:t=a+(n+1)+(n+1):=by change a+W.eval v+W.eval v=_;rw [wd]
  have pos_:pos=t+(n+1):=by change t+W.eval v=_;rw [wd]
  have q_:bk=pos+(n+1):=by change pos+W.eval v=_;rw [wd]
  have room:C=bk+(n+1)*(n+1):=by change (endRank (table N R S) N).eval v=_;rw [rank_end,nv]
  have uu:U=a+(r+s)+1:=by change a+(R.eval v+S.eval v)+1=_;rw [rv,sv]
  have lower:n+(n+1)≤Q:=by dsimp [Q];omega
  have mask_:text_ U m C (interval (.constant 0) N) v=Explicit.Original.allowed B:=by
    rw [interval_ _ _ _ _ _ _ (by rw [nv];omega) (by change 0+N.eval v≤C;rw [nv];omega),nv,view_ofFn]
    apply congrArg List.ofFn;funext i;exact (u.previous.mask i.val i.isLt).trans (Explicit.Scan.mem_at B i)
  have next_:text_ U m C (interval (cursor N R S) W) v=BitStream.low (n+1) (j+1) []:=by
    rw [interval_ _ _ _ _ _ _ (by rw [wd];omega) (by change pos+W.eval v≤C;rw [wd];omega),wd];exact u.next
  have value_:text_ U m C (interval (newTotal N R S) W) v=BitStream.low (n+1) (val+amount) []:=by
    rw [interval_ _ _ _ _ _ _ (by rw [wd];omega) (by change t+W.eval v≤C;rw [wd];omega),wd];exact u.total
  have eqs:text_ U m C (interval (dataAt N) G) v=equations L:=by
    rw [interval_ _ _ _ _ _ _ (by rw [gd];omega) (by rw [qd,gd];omega),qd,gd];exact u.previous.bits
  let body:=Plan.seq (interval (.constant 0) N) (.seq (interval (cursor N R S) W) (.seq (interval (newTotal N R S) W) (interval (dataAt N) G)))
  have data_:text_ U m C body v=payload L B (j+1) (val+amount):=by dsimp only [body];rw [text_,text_,text_,mask_,next_,value_,eqs];rfl
  let args:=arguments N R S
  have env:(fun i=>(args i).eval v)=![n,r,s]:=by funext i;fin_cases i <;>first |exact nv|exact rv|exact sv
  have fits:∀i,(args i).eval v≤U:=by
    intro i;rw [congrFun env i];fin_cases i
    · change n≤U;omega
    · change r≤U;omega
    · change s≤U;omega
  have full:=NativeGraphFrame.framed (by decide:3≤252) args body v m C U fits
  rw [env,data_] at full
  have f:=checked N R S v m u nv active
  change (done_ N R S).holds v m C ↔ j+1=2^B.card at f
  have first:text_ U m C (put (done_ N R S)) v=[decide (j+1=2^B.card)]:=by rw [one_];apply congrArg (fun b:Bool=>[b]);rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq];exact f
  change text_ U m C (Plan.seq (put (done_ N R S)) (NativeGraphFrame.frame _ _ body)) v=_
  rw [text_,first,full];rfl

def nextFile (L:BackdoorCount.Input n r) (B:Support n) (j val v:ℕ):ReductionLanguages.Input:=
  Fields.word (decide (j+1=2^B.card)::Fields.bits (file L B (j+1) (val+v)))

theorem return_printer:∃P:ReductionLanguages.Decider,∃o:Fin P.k,∃f:ReductionLanguages.Input→ReductionLanguages.Input,∃C e:ℕ,
    PrintsWithin P o f (fun M=>C*(M+1)^e) ∧ ∀{n r:ℕ} (L:BackdoorCount.Input n r) (B:Support n) (j val amount d:ℕ),
      j<2^B.card→d≤n+1→amount<2^d→
      f (RawFamily.binarySource (by decide:3≤252) ![n,r,(occurrences L).length] (payload L B j val++BitStream.low d amount []))=nextFile L B j val amount:=by
  let N:Term 3:=.var 0;let R:Term 3:=.var 1;let S:Term 3:=.var 2
  obtain ⟨P,o,f,A,e,clock,go⟩:=physical (by decide:3≤252) (submit N R S) (published N R S) (limit N R S) (ceiling N R S)
  refine ⟨P,o,f,A,e,clock,?_⟩;intro n r L B j val amount d live small fits
  let v:Fin 3→ℕ:=![n,r,(occurrences L).length];let xs:=payload L B j val++BitStream.low d amount []
  have res:=go v xs (Nat.zero_lt_succ _);have st:=updated L B j val amount d N R S v rfl rfl rfl small fits
  have data_:=res.trans (publication L B j val amount N R S v _ rfl rfl rfl st live)
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word data_)

end Paper7.QuadraticVerifier.BackdoorCount.Branches.State
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Branches.State.return_printer

