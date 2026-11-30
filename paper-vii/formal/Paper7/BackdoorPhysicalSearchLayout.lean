import Paper7.BackdoorPhysicalCountLoop

namespace Paper7.QuadraticVerifier.BackdoorCount.Combined
open Explicit CircuitLanguages CircuitLanguages.Preparation CountCompiler.GateCNF NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter NativePhysicalSlots.Stream PermissionBareRecordRelation

abbrev SearchState (n:ℕ):=Bool × Support n
def marked (L:BackdoorCount.Input n r) (A:Support n) (st:SearchState n):List Bool:=Explicit.Original.payload L A++Explicit.Original.record st
def enriched (L:BackdoorCount.Input n r) (A:Support n) (b:ℕ) (st:SearchState n) (extra:List Bool):ReductionLanguages.Input:=
  RawFamily.binarySource (by decide:4≤252) (Explicit.Original.values n r (occurrences L).length (min b n)) (marked L A st++extra)
def dims (N R S:Term k):Fin 3→Term k:=![N,R,S]
def endMask (N R S:Term k):Term k:=((Explicit.Original.bodySize N R S).plus (.constant 1)).plus N
def capacity (N R S:Term k):Term k:=(((endMask N R S).plus (Branches.State.wide N)).plus (R.plus S)).plus (.constant 1)
def flag (N R S:Term k):Rel k:=.read (Explicit.Original.bodySize N R S)
def emptyRows:BackdoorCount.Input 0 0:=fun i=>i.elim0
def dummy:ReductionLanguages.Input:=Branches.State.file emptyRows ∅ 0 0
def request (L:BackdoorCount.Input n r) (st:SearchState n):ReductionLanguages.Input:=
  if st.1 then Branches.State.file L st.2 0 0 else dummy
def answer (L:BackdoorCount.Input n r):List Bool:=BitStream.low (n+1) (accepted L).card []
def response (L:BackdoorCount.Input n r) (ok:Bool):List Bool:=if ok then true::answer L else [false]
def reply (L:BackdoorCount.Input n r) (ok:Bool):List Bool:=if ok then answer L else answer emptyRows
def charge (L:BackdoorCount.Input n r) (st:SearchState n):ℕ:=if st.1 then Branches.mass L st.2 else Branches.mass emptyRows ∅

theorem data_size (L:BackdoorCount.Input n r) (A:Support n) (st:SearchState n):
    (marked L A st).length=(Explicit.Original.payload L A).length+1+n:=by
  simp only [marked,List.length_append,Explicit.Original.record,List.length_cons,Explicit.Original.allowed,List.length_ofFn];omega

theorem read (L:BackdoorCount.Input n r) (A:Support n) (st:SearchState n) (ys:List Bool):
    let xs:=marked L A st++ys;let p:=(Explicit.Original.payload L A).length;let m:=memory xs
    m (p:ℕ)=st.1 ∧ view m (p+1) n=Explicit.Original.allowed st.2 ∧
    view m n (Branches.State.equations L).length=Branches.State.equations L ∧ view m (p+1+n) ys.length=ys:=by
  let pre:=Explicit.Original.payload L A;let p:=pre.length;let ms:=Explicit.Original.allowed st.2;let xs:=marked L A st++ys
  have mask:ms.length=n:=List.length_ofFn
  have bit_:Segment xs p [st.1]:=⟨pre,ms++ys,by simp only [xs,marked,pre,ms,Explicit.Original.record,List.append_assoc,List.cons_append];rfl,rfl⟩
  have masks:Segment xs (p+1) ms:=⟨pre++[st.1],ys,by simp only [xs,marked,pre,ms,Explicit.Original.record,List.append_assoc,List.cons_append,List.nil_append],by simp [p]⟩
  have orig:Segment xs 0 (Explicit.Original.allowed A++Branches.State.equations L):=⟨[],Explicit.Original.record st++ys,by simp only [xs,marked,Explicit.Original.payload,Branches.State.equations,List.nil_append,List.append_assoc],rfl⟩
  have ts:=segment_right orig;rw [show (Explicit.Original.allowed A).length=n from List.length_ofFn,Nat.zero_add] at ts
  have ext:Segment xs (p+1+n) ys:=⟨marked L A st,[],by simp [xs],data_size L A st⟩
  have first:=segment_bit bit_ 0 (by simp)
  have mr:=PairAppend.segment_view masks;rw [mask] at mr
  exact ⟨by simpa only [Nat.add_zero] using first,mr,PairAppend.segment_view ts,PairAppend.segment_view ext⟩

theorem geometry (L:BackdoorCount.Input n r) (A:Support n) (N R S:Term k) (v:Fin k→ℕ)
    (hn:N.eval v=n) (hr:R.eval v=r) (hs:S.eval v=(occurrences L).length):
    let p:=(Explicit.Original.payload L A).length;let s:=(occurrences L).length
    (Branches.State.area N R S).eval v=(Branches.State.equations L).length ∧ (Explicit.Original.bodySize N R S).eval v=p ∧
      (endMask N R S).eval v=p+1+n ∧ (capacity N R S).eval v=p+1+n+(n+1)+(r+s)+1:=by
  have ar:(Branches.State.area N R S).eval v=(Branches.State.equations L).length:=by change (S.times R).eval v+(S.times N).eval v=_;rw [Term.times_value,Term.times_value,hn,hr,hs,Branches.State.eq_size]
  have loc:(Explicit.Original.bodySize N R S).eval v=(Explicit.Original.payload L A).length:=by
    change N.eval v+(Branches.State.area N R S).eval v=_;rw [hn,ar,Branches.State.eq_size,Explicit.Original.payload_length]
  have tail_:(endMask N R S).eval v=(Explicit.Original.payload L A).length+1+n:=by change (Explicit.Original.bodySize N R S).eval v+1+N.eval v=_;rw [loc,hn]
  refine ⟨ar,loc,tail_,?_⟩;change (endMask N R S).eval v+(N.eval v+1)+(R.eval v+S.eval v)+1=_;rw [tail_,hn,hr,hs]

theorem flag_value (L:BackdoorCount.Input n r) (A:Support n) (st:SearchState n) (ys:List Bool) (N R S:Term k) (v:Fin k→ℕ)
    (hn:N.eval v=n) (hr:R.eval v=r) (hs:S.eval v=(occurrences L).length):
    (flag N R S).holds v (memory (marked L A st++ys)) ((capacity N R S).eval v) ↔ st.1=true:=by
  have g:=geometry L A N R S v hn hr hs
  have pos:(Explicit.Original.payload L A).length<(capacity N R S).eval v:=by rw [g.2.2.2];omega
  change _< _ ∧ _=true ↔ _;rw [g.2.1,(read L A st ys).1,and_iff_right pos]

end Paper7.QuadraticVerifier.BackdoorCount.Combined
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Combined.flag_value

