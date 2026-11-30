import Paper7.NormalBarrierSparseWalshCITapeSortFile

/-! Prepending a fixed binary header to an arbitrarily long ordinary
file takes linear time. Each one-bit stage emits the preceding source
bit while reading the current one and flushes its last bit at EOF. -/
namespace Paper7.NormalBarrier.SparseWalshCI.FixedPrefix
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def shift (b:Bool):FinitePass.Spec Bool:=⟨b,fun m=>if m=b then [] else [true],if_pos rfl,
  fun s x=>(x,some s),some⟩
theorem shift_exact (b s:Bool) (xs:Word):
    let u:=FinitePass.scan (shift b) s xs
    u.2++[u.1]=s::xs := by
  induction xs generalizing s with
  | nil=>rfl
  | cons x xs ih=>
    change (s::(FinitePass.scan (shift b) x xs).2)++[_]=s::x::xs
    exact congrArg (List.cons s) (ih x)

theorem bit (b:Bool):∃D:Decider,∃o:Fin D.k,∃A:ℕ,∀x:Word,
    ∃t≤(x.length+1)*A,FileCall.Returns D o (Fields.word x) (Fields.word (b::x)) t t := by
  have uniq:Function.Injective (shift b).code:=by intro r t;cases b <;>cases r <;>cases t <;>decide
  obtain ⟨D,o,A,run⟩:=FinitePass.physical (shift b) uniq
  exact ⟨D,o,A,fun x=> shift_exact b b x ▸ (run x)⟩

def copyPass:FinitePass.Spec Unit:=⟨(),fun _=>[],rfl,fun _ b=>((),some b),fun _=>none⟩
theorem copy_exact (xs:Word):FinitePass.scan copyPass () xs=((),xs) := by
  induction xs with | nil=>rfl | cons x xs ih=>change ((FinitePass.scan copyPass () xs).1,x::(FinitePass.scan copyPass () xs).2)=_;rw [ih]
theorem run (pre:Word):∃D:Decider,∃o:Fin D.k,∃A:ℕ,∀x:Word,
    ∃t≤(x.length+1)*A,FileCall.Returns D o (Fields.word x) (Fields.word (pre++x)) t t := by
  induction pre with
  | nil=>
    obtain ⟨D,o,A,go⟩:=FinitePass.physical copyPass (by intro s t _;exact Subsingleton.elim s t)
    refine ⟨D,o,A,?_⟩;intro x
    have eq_:FinitePass.result copyPass x=x:=by change (FinitePass.scan copyPass () x).2++[]=x;rw [copy_exact,List.append_nil]
    simpa only [eq_,List.nil_append] using go x
  | cons b pre ih=>
    obtain ⟨D,o,A,go⟩:=ih;obtain ⟨F,j,B,step⟩:=bit b
    refine ⟨call D o F,slot o j,A+(pre.length+1)*B+1,?_⟩;intro x
    obtain ⟨t,pt,st⟩:=go x;obtain ⟨u,pu,su⟩:=step (pre++x)
    obtain ⟨z,pz,sz⟩:=FileCall.executed D o F j _ _ _ _ _ _ _ st su
    have factor (n p:ℕ):p+n+1≤(n+1)*(p+1):=by nlinarith [Nat.zero_le (n*p)]
    have tail:(pre++x).length+1≤(x.length+1)*(pre.length+1):=by rw [List.length_append];exact factor _ _
    have right:=pu.trans (Nat.mul_le_mul_right B tail)
    rw [Nat.mul_assoc] at right
    refine ⟨z,?_,TapeSort.clock sz⟩
    rw [Nat.mul_add (x.length+1) _ 1,Nat.mul_add (x.length+1) A _,Nat.mul_one];omega

end Paper7.NormalBarrier.SparseWalshCI.FixedPrefix
#print axioms Paper7.NormalBarrier.SparseWalshCI.FixedPrefix.run

