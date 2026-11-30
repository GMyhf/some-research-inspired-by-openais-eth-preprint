import Paper7.QuantumDoubledTopology

/-! Count actual incidence fibres in the doubled native graph.
An equality vertex owns precisely its two named final edges.
A segment receives at most two original edges plus one new edge;
every original side bit and every terminal wire name is recoverable. -/
noncomputable section
namespace Paper7.QuantumDoubled
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumTerminal
open scoped Classical
theorem index_injective (gs:List (Gate n)) (x z:Basis n):Function.Injective (index gs x z):=by
  intro a b h;apply Fin.ext;have eq:=congrArg Fin.val h;change sizeB gs x+a.val=sizeB gs x+b.val at eq;omega
theorem lfound (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (j:Row gs x z) (s:Bool) (u:Edge gs J)
    (hit:left gs x z J u=.inl (j,s)):∃e,endpoint gs x z true e=j ∧ u=oldEdge s e:=by
  rcases u with (e|e)|⟨i,b⟩
  · change Sum.inl (endpoint gs x z true e,false)=Sum.inl (j,s) at hit
    obtain ⟨h,rfl⟩:=Prod.mk.inj (Sum.inl.inj hit);exact ⟨e,h,rfl⟩
  · change Sum.inl (endpoint gs x z true e,true)=Sum.inl (j,s) at hit
    obtain ⟨h,rfl⟩:=Prod.mk.inj (Sum.inl.inj hit);exact ⟨e,h,rfl⟩
  · contradiction
theorem left_degree (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (j:Vertex gs x z J):
    Fintype.card {u:Edge gs J // left gs x z J u=j}≤4:=by
  cases j with
  | inl j=>
    rcases j with ⟨j,s⟩
    let lift_:{e:Fin (4*stages gs)//endpoint gs x z true e=j}→{u:Edge gs J//left gs x z J u=.inl (j,s)}:=
      fun e=>⟨oldEdge s e.1,by rw [old_left,e.2]⟩
    have onto:Function.Surjective lift_:=by
      intro u;obtain ⟨e,own,h⟩:=lfound gs x z J j s u.1 u.2;exact ⟨⟨e,own⟩,Subtype.ext h.symm⟩
    exact (Fintype.card_le_of_surjective lift_ onto).trans (actual_degree gs x z true j)
  | inr i=>
    let lift_:Bool→{u:Edge gs J//left gs x z J u=.inr i}:=fun b=>⟨.inr (i,b),rfl⟩
    have onto:Function.Surjective lift_:=by
      rintro ⟨(e|e)|⟨j,b⟩,h⟩ <;>first | contradiction | skip
      change Sum.inr j=Sum.inr i at h;obtain rfl:=Sum.inr.inj h;exact ⟨b,rfl⟩
    exact (Fintype.card_le_of_surjective lift_ onto).trans (by decide)
def tag (u:Edge gs J):Option (Fin (4*stages gs)):=match u with | .inl (.inl e)=>some e | .inl (.inr e)=>some e | .inr _=>none
theorem determined (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (a b:Edge gs J)
    (h:right gs x z J a=right gs x z J b) (t:tag a=tag b):a=b:=by
  rcases a with (e|e)|⟨i,u⟩ <;>rcases b with (f|f)|⟨j,v⟩
  all_goals first
    | exact congrArg (fun p=>Sum.inl (Sum.inl p)) (Option.some.inj t)
    | exact congrArg (fun p=>Sum.inl (Sum.inr p)) (Option.some.inj t)
    | exact Bool.noConfusion (congrArg Prod.snd h)
    | solve | cases t
    | next =>
      change (index gs x z i.val,u)=(index gs x z j.val,v) at h
      obtain ⟨eq,rfl⟩:=Prod.mk.inj h
      have same:i=j:=Subtype.ext (index_injective gs x z eq)
      rw [same]
theorem valid (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (u:Edge gs J) (e:Fin (4*stages gs))
    (h:tag u=some e):endpoint gs x z false e=(right gs x z J u).1:=by
  rcases u with (a|a)|⟨i,b⟩ <;>first | exact congrArg _ (Option.some.inj h).symm | contradiction
theorem right_degree (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (j:Segment gs x z):
    Fintype.card {u:Edge gs J//right gs x z J u=j}≤3:=by
  let I:={e:Fin (4*stages gs)//endpoint gs x z false e=j.1}
  let f:=fun u:{e:Edge gs J//right gs x z J e=j}=> (tag u.1).pmap (fun e he=>(⟨e,he⟩:I))
    (fun e he=>(valid gs x z J u.1 e he).trans (congrArg Prod.fst u.2))
  have map_ (o:Option (Fin (4*stages gs))) (ok:∀e,o=some e→endpoint gs x z false e=j.1):
      (o.pmap (fun e he=>(⟨e,he⟩:I)) ok).map Subtype.val=o:=by cases o <;>rfl
  have restore (u:{e:Edge gs J//right gs x z J e=j}):(f u).map Subtype.val=tag u.1:=map_ _ _
  have inj:Function.Injective f:=by
    intro a b h;apply Subtype.ext;apply determined gs x z J a.1 b.1 (a.2.trans b.2.symm)
    rw [←restore a,←restore b,h]
  have h:=Fintype.card_le_of_injective f inj;rw [Fintype.card_option] at h
  have small:Fintype.card I≤2:=actual_degree gs x z false j.1
  exact h.trans (Nat.succ_le_succ small)
#print axioms left_degree
#print axioms right_degree
end Paper7.QuantumDoubled
end
