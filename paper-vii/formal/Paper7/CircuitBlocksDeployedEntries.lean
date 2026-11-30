import Paper7.CircuitBlocksDeployedBlock
import Paper7.CircuitBlocksDeployedEqual
import Paper7.NativeDfsFiniteDispatch
/-! The combined vertex name physically selects the one costly block
evaluation or the actual bounded-degree equality entry. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment
open Monomial Monomial.SourceGraph NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] FileCall.Returns

theorem entry_file:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀q:Question,
    let P:=A*(q.x.main+1)^e
    ∃t≤2^q.x.height*P,FileCall.Returns D o (Fields.word q.source) (Fields.word q.result) t P:=by
  obtain ⟨left_,l,B,b,low⟩:=nonblock_file.returns
  obtain ⟨right_,r,H,h,high⟩:=block_file
  let L:Routine:=⟨left_,l⟩;let R:Routine:=⟨right_,r⟩
  obtain ⟨choice,G,g,choose⟩:=Routines.marked L R
  have flagged:Prints Question.source (fun q=>q.block::q.source):=get_mark.append (copy _)
  obtain ⟨Z,o,K,k,join⟩:=forward flagged choice.device choice.out
  let sz:=fun n:ℕ=>320*(n+1)^2
  have fee:PolyBound (fun n=>K*(sz n+1)^k+1+G*(sz n+1)^g+B*(sz n+1)^b+H*(n+1)^h):=by
    dsimp only [sz];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=fee;refine ⟨Z,o,A,e,?_⟩;intro q
  let n:=q.x.main;let exp:=2^q.x.height;let N:=q.source.length;let P:=A*(n+1)^e
  let pre:=K*(N+1)^k;let gate:=G*(N+1)^g;let inexpensive:=B*(N+1)^b;let internal:=H*(n+1)^h;let work:=inexpensive+internal
  have size_:N≤sz n:=query_size q
  have money:pre+1+gate+work≤P:=by
    have part (c d:ℕ):c*(N+1)^d≤c*(sz n+1)^d:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right size_ 1) _)
    have f:=part K k;have c:=part G g;have w:=part B b;have p:=pay n
    change K*(sz n+1)^k+1+G*(sz n+1)^g+B*(sz n+1)^b+H*(n+1)^h≤P at p
    dsimp only [pre,gate,work,internal,inexpensive];omega
  have pos:0<exp:=Nat.two_pow_pos _
  have ran:∃t≤exp*work,(if q.block then R else L).takes q.source q.result t work:=by
    by_cases hq:q.i.val<q.x.b
    · rw [show q.block=true from decide_eq_true hq,if_pos rfl]
      obtain ⟨t,le,got⟩:=high ⟨q,hq⟩
      exact ⟨t,le.trans (Nat.mul_le_mul_left _ (Nat.le_add_left ..)),space_mono got (Nat.le_add_left ..)⟩
    · rw [show q.block=false from decide_eq_false hq,if_neg Bool.false_ne_true]
      obtain ⟨t,le,got⟩:=low ⟨q,hq⟩
      have cheap:t≤work:=le.trans (Nat.le_add_right ..)
      exact ⟨t,cheap.trans (Nat.le_mul_of_pos_left _ pos),space_mono got cheap⟩
  obtain ⟨t,ht,did⟩:=ran;obtain ⟨u,hu,branch⟩:=choose q.block q.source q.result t work did
  obtain ⟨v,hv,done_⟩:=join q (Fields.word q.result) u (gate+work) branch
  change u≤gate+t at hu;change v≤pre+1+u at hv
  have rise:pre+1+gate≤exp*(pre+1+gate):=Nat.le_mul_of_pos_left _ pos
  have expanded:exp*(pre+1+gate)+exp*work≤exp*P:=by rw [←Nat.mul_add];exact Nat.mul_le_mul_left exp money
  exact ⟨v,by change v≤exp*P;omega,space_mono done_ (by change max pre (gate+work)≤P;omega)⟩

theorem all_entries:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀(x:Partition) (q:ℕ) (prime:q.Prime),
    let P:=A*(x.main+1)^e
    OriginalEntries ⟨x.data,q,x.original⟩ x.sign x.mag prime D o (x.w+2) (2^x.height*P) P:=by
  obtain ⟨D,o,A,e,run_⟩:=entry_file;refine ⟨D,o,A,e,?_⟩
  intro x q prime;dsimp only;intro σ i
  let a:Question:=⟨x,σ,i⟩;let v:=visit ⟨x.data,q,x.original⟩ x.sign x.mag prime σ i
  have spins:v.spins=a.spins:=visit_ports a q prime
  have query:Leaf.oldRequest v=a.source:=congrArg (fun xs=>pair x.original (pair (CircuitEncoding.Code.field a.wide a.i.val) xs)) spins
  have result:Leaf.signed v=a.result:=congrArg (fun xs=>false::x.mag i xs) spins
  change (Leaf.signed v).length≤x.w+2 ∧ _
  rw [result]
  constructor
  · change (BitStream.low (x.w+1) (x.amount_ i a.spins) []).reverse.length+1≤x.w+2
    rw [List.length_reverse,BitStream.low_length,List.length_nil]
  · obtain ⟨t,ht,ok⟩:=run_ a;refine ⟨t,ht,?_⟩
    change FileCall.Returns D o (Fields.word (Leaf.oldRequest v)) (Fields.word a.result) _ _
    rw [query];exact ok

end Paper7.CircuitBlocks.Boundary.Deployment
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.all_entries
