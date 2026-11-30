import Paper7.OraclePostprocessCall
import Paper7.CircuitOracleRelativeCounts

/-! An actual oracle file followed by a total ordinary decider is a
single real paired-witness verifier over the same oracle. -/
namespace Paper7.CircuitLanguages.Relativized.Postprocess
open ReductionLanguages WordSimulation.MultiTape

theorem decides {M : Relativized.Machine q k} {out : Fin k} {D : Decider}
    {A : Word→Bool} {f : Input→Input} {P Q W : ℕ→ℕ}
    (first : OutputHome.PrintsWithin M out A f P)
    (second : HaltsWithin D Q) (bound : ∀x,Q (f x).1≤W x.1):
    Relativized.DecidesWithin (call M out D) A (fun x=>Accepts D (f x)) (fun n=>P n+1+W n):=by
  intro x
  obtain ⟨n,hn,halt,head,cells⟩:=first x
  obtain ⟨u,hu,stop,correct⟩:=accepts_clock D Q second (f x)
  obtain ⟨t,ht,done_,answer,_⟩:=called M out D A x (f x) n u halt head cells stop
  have cost:=bound x
  refine ⟨t,by change t≤P x.1+1+W x.1;omega,done_,?_⟩
  exact (congrArg (fun b:Bool=>b=true) answer).to_iff.trans correct

theorem verifier {M : Relativized.Machine q k} {out : Fin k} (D : ReductionLanguages.Verifier)
    {A : Word→Bool} {f : Input→Input} {P B : ℕ→ℕ}
    (first : OutputHome.PrintsWithin M out A f P)
    (length_ : ∀x,(f x).1≤B x.1) (p : PolyBound P) (b : PolyBound B):
    ∃V : Complexity.Verifier A,∀x,Complexity.Accept A V.device x↔Accepts D.decider (f x):=by
  let W (n : ℕ):=D.coefficient*(B n+1)^D.degree
  have poly : PolyBound (fun n=>P n+1+W n):=by
    unfold W
    repeat' first | exact p | exact b | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,e,cost⟩:=poly
  have done_:=decides first D.halts (show ∀x,D.coefficient*((f x).1+1)^D.degree≤W x.1 from
    fun x=>Nat.mul_le_mul_left D.coefficient
      (Nat.pow_le_pow_left (Nat.add_le_add_right (length_ x) 1) D.degree))
  let V:Complexity.Verifier A:=⟨_,_,call M out D.decider,C,e,by
    intro x;obtain ⟨t,ht,halt,_⟩:=done_ x
    exact ⟨t,ht.trans (cost x.1),halt⟩⟩
  refine ⟨V,?_⟩;intro x
  obtain ⟨t,_,halt,correct⟩:=done_ x
  exact (Complexity.observed x t halt).symm.trans correct

#print axioms decides
#print axioms verifier
end Paper7.CircuitLanguages.Relativized.Postprocess
