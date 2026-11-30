import Paper7.DegreeThreePlaneOuterCompose

/-! Following an entire measured polygonal edge gives a directed path
through all of its own numbered bends. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Corridor
variable {V E X:Type} (G:Graph V E) (n:E→ℕ) (p:Node V n→X)
def along (e:E) (i:ℕ):X:=if z:i=0 then p (.inl (G.src e)) else
  if h:i≤n e then p (.inr ⟨e,⟨i-1,by omega⟩⟩) else p (.inl (G.dst e))

private theorem from_ (e:E) (i:Fin (n e+1)):along G n p e i.val=p (start G n ⟨e,i⟩):=by
  refine Fin.cases ?_ (fun j=>?_) i
  · rfl
  · dsimp only [start,Fin.cases_succ,Fin.val_succ]
    rw [along,dif_neg (by omega),dif_pos (by have:=j.isLt;omega)];rfl
private theorem to_ (e:E) (i:Fin (n e+1)):along G n p e (i.val+1)=p (stop G n ⟨e,i⟩):=by
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp only [stop,Fin.lastCases_last,Fin.val_last]
    rw [along,dif_neg (by omega),dif_neg (by omega)]
  · simp only [stop,Fin.lastCases_castSucc,Fin.coe_castSucc]
    rw [along,dif_neg (by omega),dif_pos (by have:=j.isLt;omega)];rfl

def through {R:X→X→Prop} {temp:X→Prop}
    (arc:∀i:Arc n,R (p (start G n i)) (p (stop G n i))) (private_:∀(e:E)(i:Fin (n e)),temp (p (.inr ⟨e,i⟩)))
    (e:E):Path R temp (p (.inl (G.src e))) (p (.inl (G.dst e))) where
  length:=n e+1
  positive:=Nat.zero_lt_succ _
  point:=along G n p e
  head:=by rw [along,dif_pos rfl]
  tail:=by rw [along,dif_neg (by omega),dif_neg (by omega)]
  step:=by
    intro i hi;let a:Fin (n e+1):=⟨i,hi⟩
    rw [show i=a.val from rfl,from_,to_];exact arc ⟨e,a⟩
  interior:=by
    intro i lo hi;rw [along,dif_neg (by omega),dif_pos (by omega)];exact private_ _ _
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Corridor
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Corridor.through
