import Paper7.CircuitBlocksHybridSource

/-! The local contract ranges over every edge assignment, including
globally inconsistent assignments. One fixed ordinary evaluator receives
the full annotated source, actual vertex name, and actual port word. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment.Hybrid
open Monomial Monomial.SourceGraph NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def Given.query (x:Given) (σ:Fin x.p.M→Bool) (i:Fin (x.p.L+x.p.R)):=
  pair x.source (pair (CircuitEncoding.Code.field (Question.mk x.p σ i).wide i.val)
    (Question.mk x.p σ i).spins)

def Given.reply (x:Given) (σ:Fin x.p.M→Bool) (i:Fin (x.p.L+x.p.R)):=
  (Question.mk x.p σ i).result

def Correct (D:Decider) (o:Fin D.k) (x:Given) (T:Fin (x.p.L+x.p.R)→ℕ) (W:ℕ):Prop:=
  ∀σ i,∃t≤T i,FileCall.Returns D o (Fields.word (x.query σ i))
    (Fields.word (x.reply σ i)) t W

def worst {n:ℕ} (T:Fin n→ℕ):ℕ:=Finset.univ.sup T

theorem worst_le {n:ℕ} (T:Fin n→ℕ) (B:ℕ) (h:∀i,T i≤B):worst T≤B:=
  Finset.sup_le (fun i _=>h i)

theorem all_entries (D:Decider) (o:Fin D.k) (x:Given) (T:Fin (x.p.L+x.p.R)→ℕ) (W:ℕ)
    (right:Correct D o x T W) (q:ℕ) (prime:q.Prime):
    OriginalEntries ⟨x.p.data,q,x.source⟩ x.p.sign x.p.mag prime D o (x.p.w+2) (worst T) W:=by
  intro σ i
  let a:Question:=⟨x.p,σ,i⟩
  let z:Task:=⟨x.p.data,q,x.source⟩
  let v:=visit z x.p.sign x.p.mag prime σ i
  have spins:v.spins=a.spins:=
    (NativeDfsLeaf.OwnerFile.combined_port (problem z (entries x.p.sign x.p.mag)).geom
      (fun _ b=>b) σ i).symm
  have query:Leaf.oldRequest v=x.query σ i:=
    congrArg (fun bs=>pair x.source (pair (CircuitEncoding.Code.field a.wide i.val) bs)) spins
  have result:Leaf.signed v=x.reply σ i:=
    congrArg (fun bs=>false::x.p.mag i bs) spins
  change (Leaf.signed v).length≤x.p.w+2 ∧ _
  rw [result]
  constructor
  · change (BitStream.low (x.p.w+1) (x.p.amount_ i a.spins) []).reverse.length+1≤x.p.w+2
    rw [List.length_reverse,BitStream.low_length,List.length_nil]
  · obtain ⟨t,ht,done_⟩:=right σ i
    refine ⟨t,ht.trans (Finset.le_sup (f:=T) (Finset.mem_univ i)),?_⟩
    change FileCall.Returns D o (Fields.word (Leaf.oldRequest v)) (Fields.word (x.reply σ i)) t W
    rw [query];exact done_

end Paper7.CircuitBlocks.Boundary.Deployment.Hybrid
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.Hybrid.all_entries
