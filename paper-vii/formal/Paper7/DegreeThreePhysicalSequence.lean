import Paper7.DegreeThreePhysicalRepresent

/-! Every finite sequence of actual record-valued updates carries the
complete remaining constraint set. No externally supplied routing
certificate or compressed graph representation is used. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PhysicalGraph
open scoped Classical

def stepJob (G:PhysicalGraph) (h:G.Sound) (p:Wired.Pair (Fin G.L)):Job:=
  ⟨G,p.val.1,p.val.2,fun eq=>p.property (h.1 eq)⟩

def sequence (G:PhysicalGraph) (h:G.Sound):List (Wired.Pair (Fin G.L))→PhysicalGraph
  | []=>G
  | p::ps=>sequence (G.stepJob h p).update ((G.stepJob h p).sound h) ps

theorem sequence_sound (G:PhysicalGraph) (h:G.Sound) (ps:List (Wired.Pair (Fin G.L))):
    (G.sequence h ps).Sound:=by
  cases ps with
  | nil=>simpa only [sequence] using h
  | cons p ps=>
    simpa only [sequence] using sequence_sound (G.stepJob h p).update ((G.stepJob h p).sound h) ps
termination_by ps.length

def sequenceEquiv (G:PhysicalGraph) (h:G.Sound) (ps:List (Wired.Pair (Fin G.L))):
    (G.wired h).Solutions ps≃(G.sequence h ps).graph.Tour:=by
  cases ps with
  | nil=>
    rw [sequence]
    exact {
      toFun:=Subtype.val
      invFun:=fun t=>⟨t,by intro p hp;cases hp⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl}
  | cons p ps=>
    rw [sequence]
    exact ((G.stepJob h p).whole_stage h ps).trans
      ((G.stepJob h p).update.sequenceEquiv ((G.stepJob h p).sound h) ps)
termination_by ps.length

theorem sequence_sizes (G:PhysicalGraph) (h:G.Sound) (ps:List (Wired.Pair (Fin G.L))):
    (G.sequence h ps).N=G.N+8*ps.length ∧
      (G.sequence h ps).M=G.M+14*ps.length ∧ (G.sequence h ps).L=G.L:=by
  cases ps with
  | nil=>simp [sequence]
  | cons p ps=>
    have q:=sequence_sizes (G.stepJob h p).update ((G.stepJob h p).sound h) ps
    rw [sequence]
    refine ⟨q.1.trans ?_,q.2.1.trans ?_,q.2.2⟩
    · change (G.N+8)+8*ps.length=G.N+8*(p::ps).length
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
    · change (G.M+14)+14*ps.length=G.M+14*(p::ps).length
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
termination_by ps.length

end Paper7.DegreeThreeHamiltonian.PhysicalGraph
#print axioms Paper7.DegreeThreeHamiltonian.PhysicalGraph.sequenceEquiv
#print axioms Paper7.DegreeThreeHamiltonian.PhysicalGraph.sequence_sizes
