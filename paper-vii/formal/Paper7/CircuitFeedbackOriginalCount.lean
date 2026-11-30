import Paper7.CircuitFeedbackControllerExecution

namespace Paper7.CircuitBlocks.Feedback.Controller
open SharedCircuit TruthCNF CircuitEncoding Boundary Boundary.Source Boundary.BlockEntry NativeBinary CapacityPatternsFinite CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier.RankReduction.Physical WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open Walsh.Replay

theorem bounded_file:
    ∃D:Decider,∃o:Fin D.k,∃K d:ℕ,∀{w g:ℕ} (p:Graph w g) (out:Fin g) (k h:ℕ),k≤w+g → h≤w →
    let x:=Fields.word (Search.Raw.bare p out k h);let cost:=Search.Raw.cost p out;let space:=K*(cost+1)^d
    let number_:=Nat.card {z:Fin w→Bool//p.run (Gate.value z) out=true}
    ∃t,t≤(volume (w+g) k+2^(h+k))*space ∧
      NativeDfsReplayExport.Saved (program Search.original) (flag Search.original) (outputWidth Search.original) D o x t space
        (outputBits w number_ (Search.choice p k h).isSome):=by
  obtain ⟨D,o,A,e,front⟩:=Search.Raw.printer
  obtain ⟨B,j,finish⟩:=Search.after_print [false] (program Search.original) (.var 0) (flag Search.original) (outputWidth Search.original)
  have pay:PolyBound (fun n=>A*(n+1)^e):=(PolyBound.constant A).mul ((PolyBound.identity.add (PolyBound.constant 1)).pow e)
  obtain ⟨K,d,all_⟩:=(PolyBound.constant B).mul ((pay.add (PolyBound.constant 1)).pow j)
  refine ⟨D,o,2*K,d,?_⟩;intro w g p out k h kb hb
  let xs:=Search.source p out;let v:=Search.values xs.length w g (Code.width w g) k h;let n:=Search.Raw.cost p out
  let m:=memory (false::xs);let old:=iterateRows ((program Search.original).rows v) m
  let x:=Fields.word (Search.Raw.bare p out k h);let budget:=A*(n+1)^e;let rounds:=volume (w+g) k+2^(h+k)
  obtain ⟨_,_,_,clear⟩:=Search.shape p out k h
  obtain ⟨s,cap,more,done_,stdout⟩:=original_steps p out k h kb hb
  obtain ⟨fits,print_⟩:=front p out k h kb hb
  obtain ⟨t,time_,saved⟩:=finish D o x v xs budget s fits rfl print_ clear more done_
  have bound:B*(budget+1)^j≤K*(n+1)^d:=all_ n
  have pos:0<rounds:=Nat.add_pos_right _ (Nat.two_pow_pos _)
  have lim:s+2≤2*rounds:=by change s+1≤rounds at cap;omega
  have doubled:K*(n+1)^d≤(2*K)*(n+1)^d:=Nat.mul_le_mul_right _ (by omega)
  have cost:t≤rounds*((2*K)*(n+1)^d):=by
    calc t≤(2*rounds)*(K*(n+1)^d):=time_.trans (Nat.mul_le_mul lim bound)
         _=rounds*((2*K)*(n+1)^d):=by ring
  refine ⟨t,cost,?_⟩
  change NativeDfsReplayExport.Saved _ _ _ D o x t (B*(budget+1)^j) (view (old (s+1)) _ _) at saved
  change view (old (s+1)) _ _=_ at stdout;rw [stdout] at saved
  obtain ⟨alltime,halt,home,bits⟩:=saved
  refine ⟨?_,halt,home,bits⟩;intro u hu q
  have visits:=alltime u hu q
  have big:((B*(budget+1)^j:ℕ):ℤ)≤(((2*K)*(n+1)^d:ℕ):ℤ):=by exact_mod_cast bound.trans doubled
  exact ⟨(neg_le_neg big).trans visits.1,visits.2.trans big⟩

/-- The original gate file, the output pointer and the two search budgets are
the entire input. One fixed ordinary computation either reports absence or
prints the exact number of original accepting assignments. -/
theorem original_file:
    ∃D:Decider,∃o:Fin D.k,∃K d:ℕ,∀{w g:ℕ} (p:Graph w g) (out:Fin g) (k h:ℕ),
    let n:=Search.Raw.cost p out;let space:=K*(n+1)^d;let count:=Nat.card {z:Fin w→Bool//p.run (Gate.value z) out=true}
    ∃t,t≤(volume (w+g) k+2^(k+h))*space ∧
      NativeDfsReplayExport.Saved (program Search.original) (flag Search.original) (outputWidth Search.original) D o
        (Search.Raw.originalInput p out k h) t space (outputBits w count (Search.Raw.answer p k h).isSome):=by
  obtain ⟨D,o,K,d,all_⟩:=bounded_file
  refine ⟨D,o,K,d,?_⟩;intro w g p out k h
  obtain ⟨t,clock,saved⟩:=all_ p out (min k (w+g)) (min h w) (min_le_right ..) (min_le_right ..)
  rw [Search.Raw.volume_clip] at clock
  have power:2^(min h w+min k (w+g))≤2^(k+h):=Nat.pow_le_pow_right (by decide) (by have kBound:=min_le_left k (w+g);have hBound:=min_le_left h w;omega)
  exact ⟨t,clock.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left power _)),saved⟩

end Paper7.CircuitBlocks.Feedback.Controller
#print axioms Paper7.CircuitBlocks.Feedback.Controller.original_file

