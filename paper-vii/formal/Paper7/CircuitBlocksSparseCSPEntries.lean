import Paper7.CircuitBlocksSparseCSPDispatch

noncomputable section
namespace Paper7.CircuitBlocks.SparseCSP
open Boundary Boundary.Deployment Boundary.Monomial Boundary.Monomial.SourceGraph
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Files.Prints FileCall.Returns

theorem job_size (q:Job) : q.old.length≤373*(q.p.given.main+1)^2 := by
  let x:=q.p.given
  let a:=q.question
  let n:=x.main
  have orig:x.source.length≤26*(n+1)^2:=Hybrid.original_length x
  have old:=Deployment.query_size a
  have sub:x.p.main≤n:=Nat.le_add_right ..
  have small:a.source.length≤320*(n+1)^2:=old.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right sub 1) 2))
  let row:=pair (CircuitEncoding.Code.field a.wide q.i.val) q.spins
  have oldSize:a.source.length=2*x.p.original.length+row.length+1:=NativeDfsLeaf.Product.pair_size ..
  have newSize:q.old.length=2*x.source.length+row.length+1:=NativeDfsLeaf.Product.pair_size ..
  have pos:0<(n+1)^2:=pow_pos (Nat.zero_lt_succ _) _
  change q.old.length≤373*(n+1)^2
  omega

theorem all_entries (D:Decider) (o:Fin D.k) :
    ∃L:Decider,∃l:Fin L.k,∃A e:ℕ,∀(p:Problem) (T W:ℕ),Evaluates p D o T W→
    let P:=A*(p.given.main+1)^e
    ∀q:ℕ,∀prime:q.Prime,OriginalEntries ⟨p.x.partition.data,q,p.source⟩ p.x.partition.sign (p.x.mag p.eval) prime L l 3 (P+T) (P+W) := by
  obtain ⟨L,l,H,h,actual⟩:=all_jobs D o
  have price:PolyBound (fun n=>H*(373*(n+1)^2+1)^h):=by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=price
  refine ⟨L,l,A,e,?_⟩
  intro p T W local_
  dsimp only
  intro q prime σ i
  let x:=p.x.partition
  let job:Job:=⟨p,σ,i⟩
  let task:Task:=⟨x.data,q,p.source⟩
  let req:=visit task x.sign (p.x.mag p.eval) prime σ i
  have spins:req.spins=job.spins:=
    (NativeDfsLeaf.OwnerFile.combined_port (problem task (entries x.sign (p.x.mag p.eval))).geom (fun _ bs=>bs) σ i).symm
  have input:Leaf.oldRequest req=job.old:=
    congrArg (fun bs=>pair p.source (pair (CircuitEncoding.Code.field job.question.wide i.val) bs)) spins
  have output:Leaf.signed req=job.result:=congrArg (fun bs=>false::p.x.mag p.eval i bs) spins
  change (Leaf.signed req).length≤3 ∧ _
  rw [output];constructor
  · change (BitStream.low 2 _ []).reverse.length+1≤3
    rw [List.length_reverse,BitStream.low_length,List.length_nil]
  · obtain ⟨t,ht,done_⟩:=actual job T W local_
    have cost:= (Nat.mul_le_mul_left H (Nat.pow_le_pow_left (Nat.add_le_add_right (job_size job) 1) h)).trans (pay p.given.main)
    refine ⟨t,ht.trans (Nat.add_le_add_right cost T),?_⟩
    change FileCall.Returns L l (Fields.word (Leaf.oldRequest req)) (Fields.word job.result) _ _
    rw [input];exact space_mono done_ (Nat.add_le_add_right cost W)

end Paper7.CircuitBlocks.SparseCSP
#print axioms Paper7.CircuitBlocks.SparseCSP.all_entries
