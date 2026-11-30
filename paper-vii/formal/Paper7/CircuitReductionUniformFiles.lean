import Paper7.CircuitReductionPolynomialGoal
import Paper7.CircuitLanguagePhysicalPair

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.WidthFiles
open CircuitEncoding ReductionLanguages CircuitLanguages.Relativized.Counter

def Printed (f:Input→Input):Prop:=∃D:Decider,∃o:Fin D.k,∃K d:ℕ,PrintsWithin D o f (fun N=>K*(N+1)^d)

theorem length_bound {f:Input→Input} (made:Printed f):∃C j:ℕ,∀x:Input,(f x).1≤C*(x.1+1)^j:=by
  obtain ⟨D,o,K,d,print_⟩:=made
  have poly:PolyBound (fun n=>n+K*(n+1)^d):=by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,j,h⟩:=poly
  exact ⟨C,j,fun x=>(Decoder.size (print_ x)).trans (h x.1)⟩

theorem after {f g:Input→Input} (made:Printed f) (E:Decider) (b:Fin E.k) (K e:ℕ)
    (step:∀x:Input,Decoder.At E b (f x) (g x) (K*(x.1+1)^e)):Printed g:=by
  obtain ⟨D,a,A,i,print_⟩:=made
  have poly:PolyBound (fun n=>A*(n+1)^i+1+K*(n+1)^e):=by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,d,lim⟩:=poly
  refine ⟨call D a E,slot a b,C,d,?_⟩;intro x
  obtain ⟨t,cap,done_⟩:=Decoder.thenAt (print_ x) (step x);exact ⟨t,cap.trans (lim x.1),done_⟩

theorem on_file {f g:Input→Input} (made:Printed f) (E:Decider) (b:Fin E.k) (K e:ℕ)
    (step:∀x:Input,Decoder.At E b (f x) (g x) (K*((f x).1+1)^e)):Printed g:=by
  obtain ⟨A,i,bound⟩:=length_bound made
  have poly:PolyBound (fun n=>K*(A*(n+1)^i+1)^e):=by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,d,cap⟩:=poly
  apply after made E b C d;intro x
  obtain ⟨t,ht,end_⟩:=step x
  have le:=Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.add_le_add_right (bound x) 1) e)
  exact ⟨t,ht.trans (le.trans (cap x.1)),end_⟩

theorem both {f:Input→Input} (made:Printed f):Printed (fun x=>Fields.word (Tagged.pairWord (Fields.bits (f x)) (Fields.bits x))):=by
  obtain ⟨A,i,bound⟩:=length_bound made
  obtain ⟨D,a,K,e,run_⟩:=made
  let F:=fun n=>K*(n+1)^e;let G:=fun n=>A*(n+1)^i
  have p (K e:ℕ):PolyBound (fun n=>K*(n+1)^e):=(PolyBound.constant _).mul ((PolyBound.identity.add (PolyBound.constant 1)).pow _)
  obtain ⟨C,d,limit⟩:=PairMedia.polynomial (p K e) (p A i)
  have all_:=PairMedia.packed D a f F G run_ bound
  refine ⟨PairMedia.pack D a,PairMedia.port D a,C,d,?_⟩
  intro x;obtain ⟨t,time,done_⟩:=all_ x;exact ⟨t,time.trans (limit x.1),done_⟩

structure LinearPresentation (L:Language) where
  width:Input→ℕ
  circuit:(x:Input)→Circuit (Fin (width x))
  coefficient:ℕ
  narrow:∀x,width x≤coefficient*(x.1+1)
  generate:Printed (fun x=>Fields.word (Code.write (circuit x)))
  accepts:∀x,L x↔∃y:Fin (width x)→Bool,(circuit x).eval y=true

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.WidthFiles
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.WidthFiles.on_file
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.WidthFiles.both

