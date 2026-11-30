import Paper7.MainUniformCountedStream
import Paper7.MainUniformLabelNumbers

/-! A public exponential work tape is physically printed and charged. The
unchanged source is preserved by the ordinary return-and-copy callback. -/
noncomputable section
namespace Paper7.MainUniform.WorkTape
open NativeDfsControl NativeDfsControl.Files Numbers NativeValueOracle.Capped
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NormalBarrier.QuotientRecovery.Collection.Stream UniformStream UniformStream.Raster

abbrev Priced {α:Type} (bill:α→ℕ) (src out:α→Word):Prop:=
  ∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀x,let P:=A*(bill x+1)^e
    ∃t≤P,FileCall.Returns D o (Fields.word (src x)) (Fields.word (out x)) t P

theorem accounted {α:Type} {bill:α→ℕ} {src out:α→Word} (h:Computes src out) (bound:∀x,(src x).length≤bill x):Priced bill src out:=by
  obtain ⟨D,o,A,e,go⟩:=h;refine ⟨D,o,A,e,?_⟩;intro x;obtain ⟨t,ht,ok⟩:=go x
  have le:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right (bound x) 1) e)
  exact ⟨t,ht.trans le,space_mono ok le⟩

theorem after {α:Type} {bill:α→ℕ} {s a b:α→Word} (first:Priced bill s a) (next:Priced bill a b):Priced bill s b:=by
  obtain ⟨D,o,K,i,go⟩:=first;obtain ⟨E,e,L,j,then_⟩:=next
  have poly:PolyBound (fun n=>K*(n+1)^i+1+L*(n+1)^j):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,d,pay⟩:=poly;refine ⟨call D o E,Preparation.slot o e,A,d,?_⟩;intro x
  obtain ⟨t,ht,ok⟩:=go x;obtain ⟨u,hu,ok'⟩:=then_ x
  obtain ⟨v,hv,done_⟩:=FileCall.executed D o E e _ _ _ _ _ _ _ ok ok'
  have bill_:=pay (bill x);refine ⟨v,?_,space_mono done_ ?_⟩
  · dsimp only at ht hu hv bill_ ⊢;omega
  · dsimp only at bill_ ⊢;omega

theorem size {α:Type} {bill:α→ℕ} {s a:α→Word} (h:Priced bill s a) (base:∀x,(s x).length≤bill x):
    ∃K d:ℕ,∀x,(a x).length≤K*(bill x+1)^d:=by
  obtain ⟨D,o,A,e,go⟩:=h
  have poly:PolyBound (fun n=>n+A*(n+1)^e):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,d,pay⟩:=poly;refine ⟨K,d,?_⟩;intro x;obtain ⟨t,ht,ok⟩:=go x
  exact (returned_length ok).trans ((Nat.add_le_add (base x) ht).trans (pay _))

theorem read_after {α:Type} {bill:α→ℕ} {s a b:α→Word} (first:Priced bill s a) (base:∀x,(s x).length≤bill x)
    (next:Computes a b):Priced bill s b:=by
  obtain ⟨L,j,scale⟩:=size first base;obtain ⟨D,o,A,e,go⟩:=next
  have poly:PolyBound (fun n=>A*(L*(n+1)^j+1)^e):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,d,pay⟩:=poly;apply after first;refine ⟨D,o,K,d,?_⟩;intro x
  obtain ⟨t,ht,ok⟩:=go x;have le: A*((a x).length+1)^e≤K*(bill x+1)^d:=
    (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right (scale x) 1) e)).trans (pay (bill x))
  exact ⟨t,ht.trans le,space_mono ok le⟩

theorem preserve {α:Type} {bill:α→ℕ} {s a:α→Word} (h:Priced bill s a) (base:∀x,(s x).length≤bill x):Priced bill s (fun x=>pair (a x) (s x)):=by
  obtain ⟨D,o,A,e,go⟩:=h
  obtain ⟨Z,z,B,b,joined⟩:=callback (copy s) (copy (fun x=>pair (a x) (s x))) D o
  have poly:PolyBound (fun n=>B*(n+(n+A*(n+1)^e)+1)^b+A*(n+1)^e):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,d,pay⟩:=poly;refine ⟨Z,z,K,d,?_⟩;intro x;obtain ⟨t,ht,ok⟩:=go x
  obtain ⟨u,hu,done_⟩:=joined x t _ ok
  have la: (a x).length≤bill x+A*(bill x+1)^e:=(returned_length ok).trans (Nat.add_le_add (base x) ht)
  have fee:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add (base x) la) 1) b)
  have le: B*((s x).length+(a x).length+1)^b+A*(bill x+1)^e≤K*(bill x+1)^d:=(Nat.add_le_add_right fee _).trans (pay _)
  exact ⟨u,hu.trans ((Nat.add_le_add_left ht _).trans le),space_mono done_ le⟩

theorem exponential {α:Type} (s:α→Word) (z:α→ℕ) (width:N s z):
    Priced (fun x=>(s x).length+2^z x) s (fun x=>tally (2^z x)):=by
  let h:=fun _:α=>0;let value:=fun (_:α) (_:ℕ)=>[true]
  obtain ⟨D,o,A,e,go⟩:=generate s z h value (totalize width) (constant _ []) (constant _ [true]) (fun _ _ _=>rfl)
  have poly:PolyBound (fun n=>n*(A*(n+1)^e)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,d,pay⟩:=poly;refine ⟨D,o,K,d,?_⟩;intro x;obtain ⟨t,ht,ok⟩:=go x
  let n:=(s x).length+2^z x
  have fe:=Nat.mul_le_mul (show 2^z x≤n from Nat.le_add_left ..) (Nat.mul_le_mul_left A
    (Nat.pow_le_pow_left (Nat.add_le_add_right (show (s x).length≤n from Nat.le_add_right ..) 1) e))
  have bill_:=fe.trans (pay n)
  have same:tables z h value x=tally (2^z x):=by
    simp [tables,file,bytes,previous,count,sample,col,h,value,Nat.mod_one,List.map_const',tally]
  rw [same] at ok;exact ⟨t,ht.trans bill_,space_mono ok bill_⟩

end Paper7.MainUniform.WorkTape
#print axioms Paper7.MainUniform.WorkTape.preserve
#print axioms Paper7.MainUniform.WorkTape.exponential
