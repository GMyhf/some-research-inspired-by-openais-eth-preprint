import Paper7.BackdoorPhysicalSearchLayout

namespace Paper7.QuadraticVerifier.BackdoorCount.Combined
open Explicit NativeBinary CircuitLanguages CircuitLanguages.Preparation PermissionBareRecordRelation NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

def seedBody (N R S:Term k):Plan k:=
  let a:=(Explicit.Original.bodySize N R S).plus (.constant 1);let w:=Branches.State.wide N
  .seq (interval a N) (.seq (many w false) (.seq (many w false) (interval N (Branches.State.area N R S))))
def seedFrame (N R S:Term k):Plan k:=NativeGraphFrame.frame (by decide:3≤252) (fun i=>NativeGraphFrame.unary (by decide:3≤252) i (dims N R S i)) (seedBody N R S)
def seedPlan (N R S:Term k):Plan k:=switch (flag N R S) (seedFrame N R S) (literal (Fields.bits dummy))

theorem seeded (L:BackdoorCount.Input n r) (A:Support n) (st:SearchState n) (N R S:Term k) (v:Fin k→ℕ)
    (hn:N.eval v=n) (hr:R.eval v=r) (hs:S.eval v=(occurrences L).length):
    let U:=(capacity N R S).eval v
    text_ U (memory (marked L A st++[])) U (seedPlan N R S) v=Fields.bits (request L st):=by
  let m:=memory (marked L A st++[]);let p:=(Explicit.Original.payload L A).length;let G:=Branches.State.area N R S
  let W:=Branches.State.wide N;let s:=(occurrences L).length;let cap:=(capacity N R S).eval v
  let pos:=(Explicit.Original.bodySize N R S).plus (.constant 1)
  have gl:=geometry L A N R S v hn hr hs
  have room:cap=p+1+n+(n+1)+(r+s)+1:=gl.2.2.2
  have left_:pos.eval v=p+1:=congrArg (·+1) gl.2.1
  have gs:G.eval v=(Branches.State.equations L).length:=gl.1
  have w:W.eval v=n+1:=congrArg (·+1) hn
  have plen:p=n+(Branches.State.equations L).length:=by rw [Branches.State.eq_size];exact Explicit.Original.payload_length L A
  have dat:=read L A st []
  have mask_:text_ cap m cap (interval pos N) v=Explicit.Original.allowed st.2:=by
    rw [interval_ _ _ _ _ _ _ (by rw [hn];omega) (by rw [left_,hn];omega),left_,hn];exact dat.2.1
  have zeros:text_ cap m cap (many W false) v=BitStream.low (n+1) 0 []:=by
    rw [many_ _ _ _ _ _ _ (by rw [w];omega),w,low_zero]
  have eqs:text_ cap m cap (interval N G) v=Branches.State.equations L:=by
    rw [interval_ _ _ _ _ _ _ (by rw [gs];omega) (by rw [gs,hn];omega),gs,hn];exact dat.2.2.1
  have fields_:text_ cap m cap (seedBody N R S) v=Branches.State.payload L st.2 0 0:=by
    change text_ cap m cap (Plan.seq (interval pos N) (.seq (many W false) (.seq (many W false) (interval N G)))) v=_
    rw [text_,text_,text_,mask_,zeros,eqs];rfl
  let a:=dims N R S
  have env:(fun i=>(a i).eval v)=![n,r,s]:=by funext i;fin_cases i <;> first |exact hn|exact hr|exact hs
  have fit:∀i,(a i).eval v≤cap:=by
    intro i;rw [congrFun env i];fin_cases i
    · change n≤cap;omega
    · change r≤cap;omega
    · change s≤cap;omega
  have packed:=NativeGraphFrame.framed (by decide:3≤252) a (seedBody N R S) v m cap cap fit;rw [env,fields_] at packed
  change text_ cap m cap (switch (flag N R S) (seedFrame N R S) (literal (Fields.bits dummy))) v=_
  rw [switch_,literal_];by_cases ok:st.1=true
  · rw [if_pos ((flag_value L A st [] N R S v hn hr hs).mpr ok)];simpa only [request,ok,ite_true] using packed
  · rw [if_neg (fun y=>ok ((flag_value L A st [] N R S v hn hr hs).mp y))];simp [request,ok]

theorem seed_printer:∃D:ReductionLanguages.Decider,∃o:Fin D.k,∃f:ReductionLanguages.Input→ReductionLanguages.Input,∃A e:ℕ,
    PrintsWithin D o f (fun n=>A*(n+1)^e) ∧ ∀{n r:ℕ} (L:BackdoorCount.Input n r) (A:Support n) (b:ℕ) (st:SearchState n),
      f (enriched L A b st [])=request L st:=by
  let N:Term 4:=.var 0;let R:Term 4:=.var 1;let S:Term 4:=.var 2
  obtain ⟨D,o,f,C,e,fee,run_⟩:=physical (by decide:4≤252) .empty (seedPlan N R S) (capacity N R S) (capacity N R S)
  refine ⟨D,o,f,C,e,fee,?_⟩;intro n r L A b st
  let v:=Explicit.Original.values n r (occurrences L).length (min b n)
  have p:=run_ v (marked L A st++[]) (Nat.zero_lt_succ _)
  have z:=p.trans (seeded L A st N R S v rfl rfl rfl)
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word z).trans (Fields.word_bits _))

end Paper7.QuadraticVerifier.BackdoorCount.Combined
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Combined.seed_printer

