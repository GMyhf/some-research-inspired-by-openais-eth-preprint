import Paper7.GlobalParityHamiltonianRouting
import Paper7.GlobalParityHamiltonianTourOrder

/-! Explicit inverse bijections between satisfying assignments and
spanning permutations of the ordinary unweighted directed graph. -/
namespace Paper7.GlobalParityHamiltonianGraph.Table
open Equiv
variable {n m h:ℕ} (T:Table n m h)
def predSize (n m h:ℕ):=n+m+2+3*h
theorem num:Fintype.card (Vertex n m h)=predSize n m h+1:=by simp [Vertex,predSize];omega
noncomputable def tour (o:Fin h→Bool):Perm (Vertex n m h):=GlobalParitySortedCycle.next (T.key o) (T.key_inj o) num
theorem complete_cycle (o:Fin h→Bool):(T.tour o).IsCycleOn Set.univ:=GlobalParitySortedCycle.spans ..
theorem zero_key (o:Fin h→Bool):T.key o (mark (0:Fin (n+m+3)))=0:=Nat.mul_zero _
theorem final_edge (o:Fin h→Bool):T.tour o (mark (Fin.last (n+m+2)))=mark 0:=by
  have bound:=GlobalParitySortedCycle.maximum (T.key o) (T.key_inj o) num _ (T.max_key o) (mark (0:Fin (n+m+3)))
  apply T.key_inj o;rw [zero_key] at bound ⊢;exact Nat.eq_zero_of_le_zero bound
theorem larger (o:Fin h→Bool) {v:Vertex n m h} (before:v≠mark (Fin.last (n+m+2))):∃w,T.key o v<T.key o w:=
  ⟨_,lt_of_le_of_ne (T.max_key o v) (fun eq=>before (T.key_inj o eq))⟩
theorem accepts (x:Fin n→Bool) (both:T.Both) (sat:T.Satisfies x) (v:Vertex n m h):T.arc v (T.tour (T.direction x) v):=by
  by_cases end_:v=mark (Fin.last (n+m+2))
  · rw [end_,final_edge];change n+m≤n+m+2 ∧ _;exact ⟨by omega,.inr ⟨rfl,rfl⟩⟩
  · exact T.adjacent x both sat v _ (GlobalParitySortedCycle.nearest _ _ num _ (T.larger _ end_))
theorem within (o:Fin h→Bool) (p:Fin h) (j:Fin 2):T.tour o (atSlot o p j.castSucc)=atSlot o p j.succ:=by
  let a:=atSlot (n:=n) (m:=m) o p j.castSucc;let b:=atSlot (n:=n) (m:=m) o p j.succ
  have step:T.key o b=T.key o a+1:=by dsimp [a,b];rw [slot_key,slot_key];simp only [Fin.val_succ,Fin.coe_castSucc];omega
  have positive:T.key o a<T.key o b:=by omega
  have nbor:=GlobalParitySortedCycle.nearest (T.key o) (T.key_inj o) num a ⟨b,positive⟩
  have le:=nbor.2 b positive
  apply T.key_inj o;change T.key o (T.tour o a)=T.key o b
  apply le_antisymm le;rw [step];exact nbor.1
theorem self_oriented (o:Fin h→Bool) (p:Fin h):orientation (T.tour o) p=o p:=by
  have first:=T.within o p 0
  cases eq:o p with
  | true=>
    have next:T.tour o (port p 0)=port p 1:=by simpa [atSlot,turn,eq] using first
    exact decide_eq_true next
  | false=>
    have next:T.tour o (port p 2)=port p 1:=by simpa [atSlot,turn,eq] using first
    apply decide_eq_false;intro same;have bad:=(T.tour o).injective (same.trans next.symm);simp [port] at bad
abbrev Tours:={f:Perm (Vertex n m h)//f.IsCycleOn Set.univ ∧ ∀v,T.arc v (f v)}
abbrev Models:={x:Fin n→Bool//T.Satisfies x}
noncomputable def generate (both:T.Both) (x:T.Models):T.Tours:=⟨T.tour (T.direction x.val),T.complete_cycle _,T.accepts _ both x.property⟩
def extract (z:T.Tours):T.Models:=⟨T.assignment z.val,T.clause_satisfied _ z.property.1 z.property.2⟩
theorem recover (both:T.Both) (x:T.Models):T.extract (T.generate both x)=x:=by
  let f:=T.tour (T.direction x.val);let ec:=T.accepts x.val both x.property
  apply Subtype.ext;funext v
  obtain ⟨p,own,_,begin_,choice⟩:=T.picked f ec v
  have op:=T.enters0 f (T.complete_cycle _) ec (by simp [variablePort,mark,port]) begin_
  have d:T.direction x.val p=true:=(T.self_oriented _ p).symm.trans op
  have ne:x.val (T.owner p)≠T.sign p:=of_decide_eq_true d
  change (!T.laneChoice f v)=x.val v
  rw [choice,own] at *;cases a:T.sign p <;> cases b:x.val v <;>simp_all
theorem restored (both:T.Both) (z:T.Tours):T.generate both (T.extract z)=z:=by
  let f:=z.val;let x:=T.assignment f
  have dirs:T.direction x=orientation f:=by
    funext p;have eq:=T.source_orientation f z.property.1 z.property.2 p
    change decide ((!T.laneChoice f (T.owner p))≠T.sign p)=orientation f p
    cases o:orientation f p <;>cases a:T.laneChoice f (T.owner p) <;>cases b:T.sign p <;>simp_all
  apply Subtype.ext;change T.tour (T.direction x)=f;rw [dirs]
  exact GlobalParitySortedCycle.unique _ _ num f (T.increases f z.property.1 z.property.2)
noncomputable def models_tours (both:T.Both):T.Models≃T.Tours:=⟨T.generate both,T.extract,T.recover both,T.restored both⟩
theorem count (both:T.Both):Nat.card T.Models=Nat.card T.Tours:=Nat.card_congr (T.models_tours both)
#print axioms models_tours
#print axioms count
end Paper7.GlobalParityHamiltonianGraph.Table

