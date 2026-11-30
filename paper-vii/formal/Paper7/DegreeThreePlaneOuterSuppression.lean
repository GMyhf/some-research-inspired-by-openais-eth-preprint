import Paper7.DegreeThreePlaneOuterPaths

/-! Given actual directed paths in a segment mesh, degree-two seam
points can be forgotten. Paths sharing a bend have the same endpoints
and are therefore the same original named edge in a simple graph. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Corridor
open scoped Classical
variable {V E X I:Type} {R:X→X→Prop} {temp:X→Prop} {G:Graph V E} {A:Layout I}

structure Wires (G:Graph V E) (R:X→X→Prop) (temp:X→Prop) where
  vertex:V↪X
  permanent:∀v,¬temp (vertex v)
  path:∀e,Path R temp (vertex (G.src e)) (vertex (G.dst e))
namespace Wires
variable (W:Wires G R temp)
def bends (e:E):ℕ:=(W.path e).length-1
def node:Node V W.bends→X:=Sum.elim W.vertex (fun z=>(W.path z.1).point (z.2.val+1))
private theorem rank {e:E} (i:Fin (W.bends e)) : i.val+1<(W.path e).length:=by have:=i.isLt;unfold bends at this;omega
private theorem time {e:E} (i:Fin (W.bends e+1)) : i.val<(W.path e).length:=by
  have:=i.isLt;have h:=(W.path e).positive;unfold bends at this;omega
private theorem terminal (e:E):W.bends e+1=(W.path e).length:=by have:=(W.path e).positive;unfold bends;omega

theorem nodes (simple:Function.Injective (fun e=>(G.src e,G.dst e))) (pin:Incoming R temp) (pout:Outgoing R temp):Function.Injective W.node:=by
  rintro (v|⟨e,i⟩) (w|⟨f,j⟩) eq
  · exact congrArg Sum.inl (W.vertex.injective eq)
  · change W.vertex v=(W.path f).point (j.val+1) at eq
    exact False.elim (W.permanent v (eq.symm ▸ (W.path f).interior _ (Nat.zero_lt_succ _) (W.rank j)))
  · change (W.path e).point (i.val+1)=W.vertex w at eq
    exact False.elim (W.permanent w (eq ▸ (W.path e).interior _ (Nat.zero_lt_succ _) (W.rank i)))
  · obtain ⟨eqs,eqd,ij⟩:=Path.meeting pin pout (W.path e) (W.path f) (W.permanent _) (W.permanent _) (W.permanent _) (W.permanent _)
      (Nat.zero_lt_succ i.val) (W.rank i) (Nat.zero_lt_succ j.val) (W.rank j) eq
    have ef:e=f:=simple (Prod.ext (W.vertex.injective eqs) (W.vertex.injective eqd));subst f
    exact congrArg Sum.inr (congrArg (Sigma.mk e) (Fin.ext (Nat.succ.inj ij)))

theorem start_ (i:Arc W.bends):W.node (start G W.bends i)=(W.path i.1).point i.2.val:=by
  rcases i with ⟨e,j⟩;refine Fin.cases ?_ (fun u=>?_) j
  · exact (W.path e).head.symm
  · rfl

theorem stop_ (i:Arc W.bends):W.node (stop G W.bends i)=(W.path i.1).point (i.2.val+1):=by
  rcases i with ⟨e,j⟩;refine Fin.lastCases ?_ (fun u=>?_) j
  · simp only [stop,Fin.lastCases_last,Fin.val_last,W.terminal];exact (W.path e).tail.symm
  · simp only [stop,Fin.lastCases_castSucc];rfl

theorem segments (simple:Function.Injective (fun e=>(G.src e,G.dst e))) (pin:Incoming R temp) (pout:Outgoing R temp)
    (s t:Arc W.bends) (left:(W.path s.1).point s.2.val=(W.path t.1).point t.2.val)
    (right:(W.path s.1).point (s.2.val+1)=(W.path t.1).point (t.2.val+1)):s=t:=by
  rcases s with ⟨e,i⟩;rcases t with ⟨f,j⟩
  have hi:=W.time i;have hj:=W.time j
  obtain ⟨ij,eqs⟩:=Path.back pin (W.path e) (W.path f) (W.permanent _) (W.permanent _) hi hj left
  let p:=W.path e;let q:=W.path f
  have a:p.length-(p.length-(i.val+1))=i.val+1:=by dsimp [p];omega
  have b:q.length-(q.length-(j.val+1))=j.val+1:=by dsimp [q];omega
  have eq:p.reverse.point (p.length-(i.val+1))=q.reverse.point (q.length-(j.val+1)):=by
    change p.point (p.length-(p.length-(i.val+1)))=q.point (q.length-(q.length-(j.val+1)))
    rw [a,b];exact right
  have eqd:=Path.back pout p.reverse q.reverse (W.permanent _) (W.permanent _)
    (Nat.sub_lt p.positive (Nat.zero_lt_succ i.val)) (Nat.sub_lt q.positive (Nat.zero_lt_succ j.val)) eq
  have ef:e=f:=simple (Prod.ext (W.vertex.injective eqs) (W.vertex.injective eqd.2));subst f
  exact congrArg (Sigma.mk e) (Fin.ext ij)

def usedDrawing (simple:Function.Injective (fun e=>(G.src e,G.dst e))) (pin:Incoming R temp) (pout:Outgoing R temp)
    (coord:X↪Point) (inMesh:∀v,A.vertex (coord (W.vertex v)))
    (laid:∀u v,R u v→∃i,A.s i=coord u ∧ A.d i=coord v):Drawing G:=by
  let p:=fun i:Arc W.bends=>(W.path i.1).point i.2.val
  let q:=fun i:Arc W.bends=>(W.path i.1).point (i.2.val+1)
  have installed (i:Arc W.bends):∃a,A.s a=coord (p i) ∧ A.d a=coord (q i):=laid _ _ ((W.path i.1).step _ (W.time i.2))
  let arc:=fun i=>Classical.choose (installed i)
  have ends (i:Arc W.bends):A.s (arc i)=coord (p i) ∧ A.d (arc i)=coord (q i):=Classical.choose_spec (installed i)
  have inj:Function.Injective arc:=by
    intro i j eq
    apply W.segments simple pin pout i j
    · exact coord.injective ((ends i).1.symm.trans ((congrArg A.s eq).trans (ends j).1))
    · exact coord.injective ((ends i).2.symm.trans ((congrArg A.d eq).trans (ends j).2))
  apply Trace.drawing (A:=A)
  refine ⟨W.bends,coord∘W.node,coord.injective.comp (W.nodes simple pin pout),?_,⟨arc,inj⟩,?_⟩
  · rintro (v|⟨e,i⟩)
    · exact inMesh v
    · have m:=(W.path e).step (i.val+1) (W.rank i)
      obtain ⟨j,js,_⟩:=laid _ _ m
      change A.vertex (coord ((W.path e).point (i.val+1)))
      rw [←js];exact (A.endpoints j).1
  · intro i;left;change A.s (arc i)=coord (W.node (start G W.bends i)) ∧ A.d (arc i)=coord (W.node (stop G W.bends i))
    rw [W.start_,W.stop_];exact ends i

def drawing (simple:Function.Injective (fun e=>(G.src e,G.dst e))) (pin:Incoming R temp) (pout:Outgoing R temp)
    (coord:X↪Point) (inMesh:∀u,A.vertex (coord u))
    (laid:∀u v,R u v→∃i,A.s i=coord u ∧ A.d i=coord v):Drawing G:=
  W.usedDrawing simple pin pout coord (fun v=>inMesh (W.vertex v)) laid
end Wires
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Corridor
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Corridor.Wires.drawing
