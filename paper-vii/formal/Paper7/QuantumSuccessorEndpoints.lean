import Paper7.QuantumClosedEndpoints

/-! The outgoing wire's unique right endpoint is the segment of the
next touching double gate, or its original terminal slot if the wire
is never used by another double gate. -/
noncomputable section
namespace Paper7.QuantumEndpointFile
open QuantumGates QuantumCyclotomic QuantumSegments QuantumFrontier QuantumCircuit QuantumNetwork
theorem next_ (u gap v:List (Gate n)) (x z:Basis n) (i j i' j':Fin n) (h:i≠j) (h':i'≠j')
    (g g':Double) (s t:Bool) (idle:name s i j∉support gap) (same:name t i' j'=name s i j):
    let pre:=record u gap i j h g;let gs:=record pre v i' j' h' g';let r:=stages u
    ∀e:Fin (4*stages gs),e.val=port_ r s true→(endpoint gs x z false e).val=slot (stages pre) t:=by
  intro pre gs r e eq
  apply located_ _ _ _ _ _ _ _ ((slots_ pre v x z i' j' h' g').2 t)
  change 0<hit e.val ((prepared pre x).2.start (name t i' j'))+hit e.val _
  rw [same,hanging u gap x i j h g s idle,eq]
  exact Nat.add_pos_left (by simp [hit,r]) _
theorem last_ (u gap:List (Gate n)) (x z:Basis n) (i j:Fin n) (h:i≠j) (g:Double) (s:Bool) (idle:name s i j∉support gap):
    let gs:=record u gap i j h g;let r:=stages u
    ∀e:Fin (4*stages gs),e.val=port_ r s true→(endpoint gs x z false e).val=3*stages gs+(name s i j).val:=by
  intro gs r e eq
  apply located_ _ _ _ _ _ _ _ (terminal gs x z (name s i j))
  change 0<hit e.val ((prepared gs x).2.start (name s i j))+hit e.val _
  rw [hanging u gap x i j h g s idle,eq];exact Nat.add_pos_left (by simp [hit,r]) _
theorem first_touch (gs:List (Gate n)) (i:Fin n):
    i∉support gs ∨ ∃(u v:List (Gate n)) (a b:Fin n) (h:a≠b) (g:Double) (s:Bool),
      gs=record u v a b h g ∧ i∉support u ∧ name s a b=i:=by
  induction gs with
  | nil=>exact Or.inl (by simp [support])
  | cons k gs ih=>
    cases k with
    | single j d=>
      rcases ih with idle|⟨u,v,a,b,h,g,s,eq,idle,same⟩
      · exact Or.inl idle
      · exact Or.inr ⟨.single j d::u,v,a,b,h,g,s,congrArg (List.cons _) eq,idle,same⟩
    | double a b h g=>
      by_cases left_:a=i
      · exact Or.inr ⟨[],gs,a,b,h,g,false,rfl,by simp [support],left_⟩
      by_cases right_:b=i
      · exact Or.inr ⟨[],gs,a,b,h,g,true,rfl,by simp [support],right_⟩
      rcases ih with idle|⟨u,v,c,d,h',g',s,eq,idle,same⟩
      · exact Or.inl (by simpa [support,Ne.symm left_,Ne.symm right_] using idle)
      · exact Or.inr ⟨.double a b h g::u,v,c,d,h',g',s,congrArg (List.cons _) eq,by simpa [support,Ne.symm left_,Ne.symm right_] using idle,same⟩
#print axioms next_
#print axioms first_touch
end Paper7.QuantumEndpointFile
end
