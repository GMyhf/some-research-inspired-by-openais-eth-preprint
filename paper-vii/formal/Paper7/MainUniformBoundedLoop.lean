import Paper7.NormalBarrierTracePhysicalClock
import Paper7.MainUniformHermiteBody

/-! Bounded ordinary-file loops for generating the layout. A step reads
the current file, writes its successor and supplies the terminal flag.
The state-size and round bounds are checked against the original input. -/
noncomputable section
namespace Paper7.MainUniform.Loops
open NativeDfsControl NativeDfsControl.Files NormalBarrier.TraceClock
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem bounded {α:Type} (src out:α→Word) (count:α→ℕ) (state:α→ℕ→Word)
    (positive:∀x,0<count x) (B b:ℕ) (size_:∀x j,j≤count x→(state x j).length≤B*((src x).length+1)^b)
    (H h:ℕ) (rounds:∀x,count x≤H*((src x).length+1)^h)
    (start:Prints src (fun x=>state x 0)) (finish:Prints (fun x=>state x (count x)) out)
    (step:Computes (fun p:Σx,Fin (count x)=>state p.1 p.2.val)
      (fun p=>decide (p.2.val+1=count p.1)::state p.1 (p.2.val+1))):Computes src out:=by
  let s:=fun p:Σx,Fin (count x)=>state p.1 p.2.val
  have kernel:Computes (from_ count state) (into count state):=(dropOne (fun _=>false) s).computes.then_ step
  have unit:Runs (from_ count state) (into count state) (fun _=>1):=by
    obtain ⟨D,o,A,e,go⟩:=kernel;exact ⟨D,o,A,e,fun x=>by simpa only [Nat.one_mul] using go x⟩
  obtain ⟨D,o,A,e,go⟩:=repeated src out count (fun _=>1) state positive (fun _=>Nat.zero_lt_one)
    B b size_ start finish unit
  have fee:PolyBound (fun n=>H*(n+1)^h*(A*(n+1)^e)+A*(n+1)^e):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,c,pay⟩:=fee
  refine ⟨D,o,C,c,?_⟩;intro x
  obtain ⟨t,ht,ok⟩:=go x
  have bill:=pay (src x).length
  dsimp only at bill
  have h_:=Nat.mul_le_mul_right (A*((src x).length+1)^e) (rounds x)
  simp only [Nat.mul_one] at ht
  exact ⟨t,show t≤C*((src x).length+1)^c by omega,space_mono ok (by omega)⟩

theorem choose {α:Type} {s l r:α→Word} {b:α→Bool}
    (flag:Computes s (fun i=>[b i])) (left:Computes s l) (right:Computes s r):
    Computes s (fun i=>if b i then l i else r i):=by
  let ctx:=fun i=>pair [b i] (pair (l i) (r i))
  have all_:Computes s ctx:=flag.both (left.both right)
  have src:=copy ctx
  exact all_.then_ (NativeDfsLeaf.MaskFile.choose src.first src.second.first src.second.second).computes

theorem sum {α:Type} (s:α→Word) (n:α→ℕ) (f:α→ℕ→ℕ) (positive:∀p,0<n p)
    (limit:Computes s (fun p=>tally (n p)))
    (entry:Computes (fun p:Σx,Fin (n x)=>pair (s p.1) (tally p.2.val)) (fun p=>tally (f p.1 p.2.val))):
    Computes s (fun x=>tally (∑j∈Finset.range (n x),f x j)):=by
  have all_:=( (copy s).computes.both limit).then_ (Computes.batch s n (fun x j=>tally (f x j)) positive entry)
  apply all_.congr
  intro x
  suffices eq_:∀m,NativeDfsBatch.collected (fun j=>tally (f x j)) m=tally (∑j∈Finset.range m,f x j) from eq_ (n x)
  intro m;induction m with
  | zero=>simp [NativeDfsBatch.collected,tally]
  | succ m ih=>rw [NativeDfsBatch.next,ih,Finset.sum_range_succ];exact (List.replicate_add ..).symm

end Paper7.MainUniform.Loops
#print axioms Paper7.MainUniform.Loops.bounded
#print axioms Paper7.MainUniform.Loops.sum
