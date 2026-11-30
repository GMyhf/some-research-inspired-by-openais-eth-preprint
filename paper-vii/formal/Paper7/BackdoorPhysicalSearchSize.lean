import Paper7.BackdoorPhysicalSearchLayout

namespace Paper7.QuadraticVerifier.BackdoorCount.Combined
open Explicit NativeBinary CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages NativeDfsControl
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

def paired (x:ReductionLanguages.Input) (ans:List Bool):ReductionLanguages.Input:=Fields.word (Counter.Tagged.pairWord ans (Fields.bits x))
theorem pair_length (x:ReductionLanguages.Input) (ans:List Bool):(paired x ans).1=2*ans.length+1+x.1:=by
  change (Counter.Tagged.pairWord ans (Fields.bits x)).length=_
  simp only [Counter.Tagged.pairWord,Fields.unary,List.length_append,List.length_replicate,List.length_cons,List.length_nil,Fields.bits,List.length_ofFn];omega

theorem added_length (hk:k≤252) (v:Fin k→ℕ) (xs ys:List Bool):
    (RawFamily.binarySource hk v (xs++ys)).1=(RawFamily.binarySource hk v xs).1+8*ys.length:=by
  change (RawFamily.file v (xs++ys)).length*8=(RawFamily.file v xs).length*8+_
  simp only [RawFamily.file,List.length_append,List.length_map,List.length_cons,List.length_nil];omega

theorem marked_length (L:BackdoorCount.Input n r) (A:Support n) (b:ℕ) (st:SearchState n) (extra:List Bool):
    (enriched L A b st extra).1=(Explicit.Original.input L A b).1+8*(n+1)+8*extra.length:=by
  unfold enriched marked Explicit.Original.input;rw [added_length,added_length]
  simp only [Explicit.Original.record,List.length_cons,Explicit.Original.allowed,List.length_ofFn]

theorem reply_length (L:BackdoorCount.Input n r) (flag_:Bool):(reply L flag_).length≤n+1:=by
  cases flag_ <;>simp [reply,answer,BitStream.low_length]

theorem capacities (L:BackdoorCount.Input n r) (A:Support n) (b:ℕ) (st:SearchState n):
    let N:=Explicit.Original.dimension L;let W:=256*N^2;let x:=Explicit.Original.input L A b;let y:=enriched L A b st [];let ans:=reply L st.1
    x.1+1≤W ∧ (paired x (Explicit.Original.record st)).1+1≤W ∧ y.1+1≤W ∧ (paired y ans).1+1≤W ∧ (enriched L A b st ans).1+1≤W:=by
  let N:=Explicit.Original.dimension L;let x:=Explicit.Original.input L A b;let y:=enriched L A b st [];let ans:=reply L st.1
  have X:x.1+1≤80*N^2:=Explicit.Original.file_bound L A b
  have ns:n+1≤N:=by change n+1≤n+r+(occurrences L).length+1;omega
  have pos:0<N:=by omega
  have sq:N≤N^2:=by rw [pow_two];simpa only [Nat.mul_one] using Nat.mul_le_mul_left N pos
  have len:(Explicit.Original.record st).length=n+1:=by simp only [Explicit.Original.record,List.length_cons,Explicit.Original.allowed,List.length_ofFn]
  have sy:y.1=x.1+8*(n+1):=by simpa only [List.length_nil,Nat.mul_zero,Nat.add_zero] using marked_length L A b st []
  have px: (paired x (Explicit.Original.record st)).1=2*(n+1)+1+x.1:=by rw [pair_length,len]
  have py: (paired y ans).1=2*ans.length+1+y.1:=pair_length ..
  have full:(enriched L A b st ans).1=x.1+8*(n+1)+8*ans.length:=marked_length ..
  have within:ans.length≤n+1:=reply_length ..
  change x.1+1≤256*N^2 ∧ (paired x _).1+1≤256*N^2 ∧ y.1+1≤256*N^2 ∧ (paired y ans).1+1≤256*N^2 ∧ (enriched L A b st ans).1+1≤256*N^2;omega

theorem clocked (D:Decider) (o:Fin D.k) (f:ReductionLanguages.Input→ReductionLanguages.Input) (A e:ℕ)
    (clock:PrintsWithin D o f (fun n=>A*(n+1)^e)) (x y:ReductionLanguages.Input) (N:ℕ) (same:f x=y) (size:x.1+1≤256*(N+1)^2):
    let W:=A*(256*(N+1)^2)^e;∃t≤W,FileCall.Returns D o x y t W:=by
  obtain ⟨t,h,stop,home,file⟩:=clock x
  have price:=h.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left size e))
  rw [same] at file
  exact ⟨t,price,Branches.State.wider price (FileCall.from_clock D o x y t ⟨stop,home,file⟩)⟩

end Paper7.QuadraticVerifier.BackdoorCount.Combined
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Combined.capacities

