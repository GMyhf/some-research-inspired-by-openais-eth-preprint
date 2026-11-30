import Paper7.BackdoorPhysicalOriginalCount

namespace Paper7.QuadraticVerifier.BackdoorCount.Deepening
open Explicit Combined NativeBinary CircuitLanguages CircuitLanguages.Preparation CountCompiler.GateCNF PermissionBareRecordRelation NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

def joined (L:BackdoorCount.Input n r) (A:Support n) (j:ℕ) (ok:Bool):ReductionLanguages.Input:=
  RawFamily.binarySource (by decide:4≤252) (Explicit.Original.values n r (occurrences L).length (min j n)) (Explicit.Original.payload L A++response L ok)
def state (L:BackdoorCount.Input n r) (A:Support n) (j:ℕ):ReductionLanguages.Input:=Fields.word (false::Fields.bits (Explicit.Original.input L A j))
def nextBits (L:BackdoorCount.Input n r) (A:Support n) (j:ℕ) (ok:Bool):List Bool:=
  if ok then true::response L true else if j=n then [true,false] else false::Fields.bits (Explicit.Original.input L A (j+1))
def larger (N R S J:Term k):Fin 4→Term k:=![N,R,S,J.plus (.constant 1)]
def raiseFrame (N R S J:Term k):Plan k:=
  NativeGraphFrame.frame (by decide:4≤252) (fun i=>NativeGraphFrame.unary (by decide:4≤252) i (larger N R S J i)) (interval (.constant 0) (Explicit.Original.bodySize N R S))
def announce (N R S J:Term k):Plan k:=
  let p:=Explicit.Original.bodySize N R S;let w:=(Branches.State.wide N).plus (.constant 1)
  switch (.read p) (.seq (literal [true]) (interval p w))
    (switch (.pure_ (.eq J N)) (literal [true,false]) (.seq (literal [false]) (raiseFrame N R S J)))

theorem raised (L:BackdoorCount.Input n r) (A:Support n) (j:ℕ) (within:j<n) (N R S J:Term k) (v:Fin k→ℕ)
    (hn:N.eval v=n) (hr:R.eval v=r) (hs:S.eval v=(occurrences L).length) (hj:J.eval v=j) (ys:List Bool):
    let cap:=(capacity N R S).eval v;let m:=memory (Explicit.Original.payload L A++ys)
    text_ cap m cap (raiseFrame N R S J) v=Fields.bits (Explicit.Original.input L A (j+1)):=by
  let raw:=Explicit.Original.payload L A;let xs:=raw++ys;let p:=Explicit.Original.bodySize N R S
  let cap:=(capacity N R S).eval v;let m:=memory xs;let f:=larger N R S J;let s:=(occurrences L).length
  have ge:=geometry L A N R S v hn hr hs
  have p_:p.eval v=raw.length:=ge.2.1;have room:cap=raw.length+1+n+(n+1)+(r+s)+1:=ge.2.2.2
  have span:Segment xs 0 raw:=⟨[],ys,rfl,rfl⟩
  have bits:text_ cap m cap (interval (.constant 0) p) v=raw:=by
    rw [interval_ _ _ _ _ _ _ (by rw [p_];omega) (by change 0+p.eval v≤cap;rw [p_];omega),p_];exact PairAppend.segment_view span
  have env:(fun i=>(f i).eval v)=Explicit.Original.values n r s (min (j+1) n):=by
    rw [Nat.min_eq_left (by omega :j+1≤n)];funext i;fin_cases i
    · exact hn
    · exact hr
    · exact hs
    · exact congrArg (·+1) hj
  have fit:∀i,(f i).eval v≤cap:=by
    intro i;rw [congrFun env i];fin_cases i
    · change n≤cap;omega
    · change r≤cap;omega
    · change s≤cap;omega
    · change min (j+1) n≤cap;omega
  have output:=NativeGraphFrame.framed (by decide:4≤252) f (interval (.constant 0) p) v m cap cap fit
  rw [env,bits] at output;exact output

theorem announced (L:BackdoorCount.Input n r) (A:Support n) (j:ℕ) (ok:Bool) (within:j≤n)
    (N R S J:Term k) (v:Fin k→ℕ) (hn:N.eval v=n) (hr:R.eval v=r) (hs:S.eval v=(occurrences L).length) (hj:J.eval v=j):
    let cap:=(capacity N R S).eval v;let m:=memory (Explicit.Original.payload L A++response L ok)
    text_ cap m cap (announce N R S J) v=nextBits L A j ok:=by
  let raw:=Explicit.Original.payload L A;let ys:=response L ok;let xs:=raw++ys;let m:=memory xs;let cap:=(capacity N R S).eval v
  let p:=Explicit.Original.bodySize N R S;let w:=(Branches.State.wide N).plus (.constant 1)
  have g:=geometry L A N R S v hn hr hs
  have loc:p.eval v=raw.length:=g.2.1
  have room:cap=raw.length+1+n+(n+1)+(r+(occurrences L).length)+1:=g.2.2.2
  have seg:Segment xs raw.length ys:=⟨raw,[],by simp [xs],rfl⟩
  have nonempty:0<ys.length:=by cases ok <;>simp [ys,response]
  have fst:ys[0]=ok:=by cases ok <;>rfl
  have at_:m (raw.length:ℕ)=ok:=by simpa only [Nat.add_zero,fst] using segment_bit seg 0 nonempty
  have tagged:(Rel.read p).holds v m cap ↔ ok=true:=by change p.eval v<cap ∧ _=true ↔ _;rw [loc,at_,and_iff_right (by omega)]
  have last: (Rel.pure_ (.eq J N)).holds v m cap ↔ j=n:=by change J.eval v=N.eval v ↔ _;rw [hj,hn]
  change text_ cap m cap (switch (.read p) _ (switch (.pure_ (.eq J N)) _ _)) v=nextBits L A j ok
  rw [switch_];by_cases found:ok=true
  · rw [if_pos (tagged.mpr found),text_,literal_]
    have l:ys.length=n+1+1:=by simp only [ys,found,response,ite_true,List.length_cons,answer,BitStream.low_length,List.length_nil,Nat.add_zero]
    have wd:w.eval v=n+1+1:=by change N.eval v+1+1=_;rw [hn]
    have rest:text_ cap m cap (interval p w) v=ys:=by
      rw [interval_ _ _ _ _ _ _ (by rw [wd];omega) (by rw [loc,wd];omega),loc,wd,←l];exact PairAppend.segment_view seg
    rw [rest];simp [nextBits,found,ys]
  · rw [if_neg (fun y=>found (tagged.mp y)),switch_]
    by_cases eq:j=n
    · rw [if_pos (last.mpr eq),literal_];simp [nextBits,found,eq]
    · rw [if_neg (fun y=>eq (last.mp y)),text_,literal_,raised L A j (by omega) N R S J v hn hr hs hj ys];simp [nextBits,found,eq]

theorem after_printer:∃D:ReductionLanguages.Decider,∃o:Fin D.k,∃f:ReductionLanguages.Input→ReductionLanguages.Input,∃H e:ℕ,
    PrintsWithin D o f (fun N=>H*(N+1)^e) ∧ ∀{n r:ℕ} (L:BackdoorCount.Input n r) (A:Support n) (j:ℕ) (ok:Bool),
    j≤n→f (joined L A j ok)=Fields.word (nextBits L A j ok):=by
  let N:Term 4:=.var 0;let R:Term 4:=.var 1;let S:Term 4:=.var 2;let J:Term 4:=.var 3
  obtain ⟨D,o,f,C,e,fee,run_⟩:=physical (by decide:4≤252) .empty (announce N R S J) (capacity N R S) (capacity N R S)
  refine ⟨D,o,f,C,e,fee,?_⟩;intro n r L A j flag_ small
  let v:=Explicit.Original.values n r (occurrences L).length (min j n)
  have q:=run_ v (Explicit.Original.payload L A++response L flag_) (Nat.zero_lt_succ _)
  have k:J.eval v=j:=Nat.min_eq_left small
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word (q.trans (announced L A j flag_ small N R S J v rfl rfl rfl k)))

end Paper7.QuadraticVerifier.BackdoorCount.Deepening
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Deepening.after_printer

