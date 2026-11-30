import Paper7.CircuitBlocksSupportSource

noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment.Support
open Monomial Monomial.SourceGraph NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def reply (x:Given) (σ:Fin x.p.M→Bool) (i:Fin (x.p.L+x.p.R)):Files.Word:=
  [false,hit x i (spins x σ i)]

def Correct (D:Decider) (o:Fin D.k) (x:Given) (T:Fin (x.p.L+x.p.R)→ℕ) (W:ℕ):Prop:=
  ∀σ i,∃t≤T i,FileCall.Returns D o (Fields.word (x.query σ i))
    (Fields.word (reply x σ i)) t W

def worst {n:ℕ} (T:Fin n→ℕ):ℕ:=Finset.univ.sup T

theorem worst_le {n:ℕ} (T:Fin n→ℕ) (B:ℕ) (h:∀i,T i≤B):worst T≤B:=
  Finset.sup_le (fun i _=>h i)

theorem all_entries (D:Decider) (o:Fin D.k) (x:Given) (T:Fin (x.p.L+x.p.R)→ℕ) (W:ℕ)
    (right:Correct D o x T W) (q:ℕ) (prime:q.Prime):
    OriginalEntries ⟨x.p.data,q,x.source⟩ (sign x) (magnitude x) prime D o 2 (worst T) W:=by
  intro σ i
  let a:Question:=⟨x.p,σ,i⟩
  let z:Task:=⟨x.p.data,q,x.source⟩
  let v:=visit z (sign x) (magnitude x) prime σ i
  have spins:v.spins=a.spins:=
    (NativeDfsLeaf.OwnerFile.combined_port (problem z (entries (sign x) (magnitude x))).geom
      (fun _ b=>b) σ i).symm
  have query:Leaf.oldRequest v=x.query σ i:=
    congrArg (fun bs=>pair x.source (pair (CircuitEncoding.Code.field a.wide i.val) bs)) spins
  have result:Leaf.signed v=reply x σ i:=
    congrArg (fun bs=>false::magnitude x i bs) spins
  change (Leaf.signed v).length≤2 ∧ _
  rw [result]
  constructor
  · rfl
  · obtain ⟨t,ht,done_⟩:=right σ i
    refine ⟨t,ht.trans (Finset.le_sup (f:=T) (Finset.mem_univ i)),?_⟩
    change FileCall.Returns D o (Fields.word (Leaf.oldRequest v)) (Fields.word (reply x σ i)) t W
    rw [query];exact done_

end Paper7.CircuitBlocks.Boundary.Deployment.Support
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.Support.all_entries
