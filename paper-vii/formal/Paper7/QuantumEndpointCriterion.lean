import Paper7.QuantumSuccessorDates

/-! Each numerical ordinal below the actual double-gate count has a
source instruction. The bounded source predicate, using only its
rank and its chronological wire marks, determines both native
endpoints for each of the four ports. -/
noncomputable section
namespace Paper7.QuantumEndpointFile
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumIncidenceBank
theorem by_rank (gs:List (Gate n)) (r:ℕ) (limit:r<stages gs):
    ∃(p q:List (Gate n)) (a b:Fin n) (h:a≠b) (g:Double),gs=record p q a b h g ∧ stages p=r:=by
  induction gs generalizing r with
  | nil=>exact False.elim (Nat.not_lt_zero _ limit)
  | cons k gs ih=>
    cases k with
    | single u op=>
      obtain ⟨p,q,a,b,h,g,eq,rank⟩:=ih r limit
      exact ⟨.single u op::p,q,a,b,h,g,congrArg (List.cons _) eq,rank⟩
    | double u v d op=>
      cases r with
      | zero=>exact ⟨[],gs,u,v,d,op,rfl,rfl⟩
      | succ r=>
        obtain ⟨p,q,a,b,h,g,eq,rank⟩:=ih r (by change r+1<stages gs+1 at limit;omega)
        exact ⟨.double u v d op::p,q,a,b,h,g,congrArg (List.cons _) eq,congrArg (·+1) rank⟩
theorem event_of_mark (gs:List (Gate n)) (t:ℕ) (s:Bool) (i:Fin n) (m:mark gs t s i.val=true):
    ∃(p q:List (Gate n)) (a b:Fin n) (h:a≠b) (g:Double),gs=record p q a b h g ∧ p.length=t ∧ name s a b=i:=by
  have live:=active_lt gs t i ⟨s,m⟩
  let p:=gs.take t;let q:=gs.drop (t+1)
  have cut:gs=p++gs[t]::q:=by rw [←List.drop_eq_getElem_cons live,List.take_append_drop]
  have len:p.length=t:=by simp only [p,List.length_take,Nat.min_eq_left live.le]
  simp only [mark,dif_pos live] at m
  cases eq:gs[t] with
  | single=>simp [eq,touched] at m
  | double a b h g=>
    rw [eq,touched,decide_eq_true_eq] at m
    exact ⟨p,q,a,b,h,g,cut.trans (by rw [eq];rfl),len,Fin.ext (by cases s <;>simpa [name] using m.symm)⟩
def criterion (gs:List (Gate n)) (left s output:Bool) (r c:ℕ):Prop:=
  if left then c=3*r+2 else if output then ∃t,∃i:Fin n,mark gs t s i.val=true ∧ stages (gs.take t)=r ∧ Choice gs t i c
  else c=slot r s
def edge (gs:List (Gate n)) (r:Fin (stages gs)) (s output:Bool):Fin (4*stages gs):=
  ⟨port_ r.val s output,by have h:=r.isLt;cases s <;>cases output <;>simp [port_] <;>omega⟩
theorem endpoint_iff (gs:List (Gate n)) (x z:Basis n) (r:Fin (stages gs)) (left s output:Bool) (c:ℕ):
    criterion gs left s output r.val c ↔ c=(endpoint gs x z left (edge gs r s output)).val:=by
  obtain ⟨p,q,a,b,h,g,decomp,rank⟩:=by_rank gs r.val r.isLt
  let e:=edge gs r s output;let es:Fin (4*stages (record p q a b h g)):=⟨e.val,by rw [←decomp];exact e.isLt⟩
  have id_:es.val=port_ (stages p) s output:=congrArg (fun z=>port_ z s output) rank.symm
  have loc (side:Bool): (endpoint gs x z side e).val=(endpoint (record p q a b h g) x z side es).val:=same_vertex decomp x z side _ _ rfl
  cases left with
  | true=>
    change (c=3*r.val+2)↔c=(endpoint gs x z true e).val
    rw [loc,gate p q x z a b h g s output es id_,rank]
  | false=>
    cases output with
    | false=>
      change (c=slot r.val s)↔c=(endpoint gs x z false e).val
      rw [loc,incoming p q x z a b h g s es id_,rank]
    | true=>
      change (∃t,∃i:Fin n,mark gs t s i.val=true ∧ stages (gs.take t)=r.val ∧ Choice gs t i c)↔c=(endpoint gs x z false e).val
      constructor
      · rintro ⟨t,i,on_,rp,ch⟩
        obtain ⟨p',q',a',b',h',g',ds,pt,name_⟩:=event_of_mark gs t s i on_
        let e':Fin (4*stages (record p' q' a' b' h' g')):=⟨e.val,by rw [←ds];exact e.isLt⟩
        have prefix_:gs.take t=p':=by rw [ds,←pt,record,List.take_left]
        have rt:stages p'=r.val:=prefix_ ▸ rp
        have src:=outcome p' q' x z a' b' h' g' s e' (congrArg (fun z=>port_ z s true) rt.symm)
        have truth:Choice gs t i (endpoint gs x z false e).val:=by
          rw [same_vertex ds x z false e e' rfl,ds,←pt,←name_];exact src
        exact choice_unique gs t i ch truth
      · rintro eq
        refine ⟨p.length,name s a b,?_,?_,?_⟩
        · rw [decomp];exact event_side .. 
        · have prefix_:gs.take p.length=p:=by rw [decomp,record,List.take_left]
          rw [prefix_,rank]
        · rw [eq,loc,decomp];exact outcome p q x z a b h g s es id_
#print axioms endpoint_iff
end Paper7.QuantumEndpointFile
end
