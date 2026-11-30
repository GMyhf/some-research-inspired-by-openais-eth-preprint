import Paper7.NativeDfsPrintedCharge

/-! Typed polynomial file computations retain real ordinary-machine
runs and an all-time space bound. Sequential composition charges the
actual printed intermediate word to the producer's elapsed steps. -/
noncomputable section
namespace Paper7.NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages FiniteControl

def Computes {α:Type u} (src out:α→Word):Prop:=
  ∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀x,let P:=A*((src x).length+1)^e
    ∃t≤P,FileCall.Returns D o (Fields.word (src x)) (Fields.word (out x)) t P

theorem Prints.computes {α:Type u} {src out:α→Word} (h:Prints src out):Computes src out:=by
  obtain ⟨D,o,A,e,exec⟩:=h.returns
  refine ⟨D,o,A,e,?_⟩
  intro x
  obtain ⟨t,ht,ok⟩:=exec x
  exact ⟨t,ht,space_mono ok ht⟩

theorem Computes.reindex {α:Type u} {β:Type v} {src out:α→Word} (h:Computes src out) (f:β→α):
    Computes (src∘f) (out∘f):=by
  obtain ⟨D,o,A,e,exec⟩:=h
  exact ⟨D,o,A,e,fun x=>exec (f x)⟩

theorem Computes.congr {α:Type u} {src out other:α→Word} (h:Computes src out) (eq:∀x,out x=other x):
    Computes src other:=by
  obtain ⟨D,o,A,e,exec⟩:=h
  refine ⟨D,o,A,e,?_⟩
  intro x
  simpa only [eq x] using exec x

theorem returned_length {D:Decider} {o:Fin D.k} {x y:Word} {t W:ℕ}
    (h:FileCall.Returns D o (Fields.word x) (Fields.word y) t W):y.length≤x.length+t:=
  Decoder.size ⟨t,le_rfl,h.1,h.2.1,h.2.2.1⟩

theorem Computes.size_bound {α:Type u} {src out:α→Word} (h:Computes src out):
    ∃A e:ℕ,∀x,(out x).length≤A*((src x).length+1)^e:=by
  obtain ⟨D,o,B,b,exec⟩:=h
  have fee:PolyBound (fun n=>n+B*(n+1)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=fee
  refine ⟨A,e,?_⟩
  intro x
  obtain ⟨t,ht,ok⟩:=exec x
  exact (returned_length ok).trans ((Nat.add_le_add_left ht _).trans (pay _))

theorem Computes.then_ {α:Type u} {src mid out:α→Word} (first:Computes src mid) (second:Computes mid out):
    Computes src out:=by
  obtain ⟨D,o,A,a,one⟩:=first
  obtain ⟨E,e,B,b,two⟩:=second
  have fee:PolyBound (fun n=>A*(n+1)^a+1+B*(n+A*(n+1)^a+1)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,c,pay⟩:=fee
  refine ⟨call D o E,Preparation.slot o e,C,c,?_⟩
  intro x
  let n:=(src x).length
  let P:=A*(n+1)^a
  let Q:=B*((mid x).length+1)^b
  obtain ⟨t,ht,r1⟩:=one x
  obtain ⟨u,hu,r2⟩:=two x
  obtain ⟨z,hz,ok⟩:=FileCall.executed D o E e _ _ _ t u P Q r1 r2
  have len:(mid x).length≤n+P:=(returned_length r1).trans (Nat.add_le_add_left ht _)
  have cost:Q≤B*(n+P+1)^b:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right len 1) b)
  have total:P+1+Q≤C*(n+1)^c:=(Nat.add_le_add_left cost _).trans (pay n)
  refine ⟨z,?_,space_mono ok ?_⟩
  · change z≤C*(n+1)^c
    change z≤t+1+u at hz
    change t≤P at ht
    change u≤Q at hu
    omega
  · change max P Q≤C*(n+1)^c
    omega

theorem Computes.concurrent {α:Type u} {src out:α→Word} (h:Computes src out):
    Computes src (fun x=>pair (out x) (src x)):=by
  obtain ⟨D,o,A,a,exec⟩:=h
  obtain ⟨Z,z,B,b,joined⟩:=callback (copy src) (copy (fun x=>pair (out x) (src x))) D o
  have fee:PolyBound (fun n=>B*(n+(n+A*(n+1)^a)+1)^b+A*(n+1)^a):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,c,pay⟩:=fee
  refine ⟨Z,z,C,c,?_⟩
  intro x
  let n:=(src x).length
  let P:=A*(n+1)^a
  obtain ⟨t,ht,run_⟩:=exec x
  obtain ⟨u,hu,done_⟩:=joined x t P run_
  have len:(out x).length≤n+P:=(returned_length run_).trans (Nat.add_le_add_left ht _)
  have cost:B*(n+(out x).length+1)^b≤B*(n+(n+P)+1)^b:=
    Nat.mul_le_mul_left B (Nat.pow_le_pow_left (by omega) b)
  have total:B*(n+(out x).length+1)^b+P≤C*(n+1)^c:=
    (Nat.add_le_add_right cost P).trans (pay n)
  refine ⟨u,?_,space_mono done_ total⟩
  change u≤B*(n+(out x).length+1)^b+t at hu
  change t≤P at ht
  change u≤C*(n+1)^c
  omega

theorem Computes.first {α:Type u} {src a b:α→Word} (h:Computes src (fun x=>pair (a x) (b x))):
    Computes src a:=h.then_ (fst_ a b).computes

theorem Computes.second {α:Type u} {src a b:α→Word} (h:Computes src (fun x=>pair (a x) (b x))):
    Computes src b:=h.then_ (snd_ a b).computes

theorem Computes.both {α:Type u} {src a b:α→Word} (left:Computes src a) (right:Computes src b):
    Computes src (fun x=>pair (a x) (b x)):=by
  have q:=right.concurrent
  have p:Computes (fun x=>pair (b x) (src x)) a:=(snd_ b src).computes.then_ left
  exact (q.then_ p.concurrent).then_ (trimmed a b src).computes

theorem Computes.append {α:Type u} {src a b:α→Word} (left:Computes src a) (right:Computes src b):
    Computes src (fun x=>a x++b x):=(left.both right).then_ (joined a b).computes

end Paper7.NativeDfsControl.Files
#print axioms Paper7.NativeDfsControl.Files.Computes.then_
#print axioms Paper7.NativeDfsControl.Files.Computes.concurrent
