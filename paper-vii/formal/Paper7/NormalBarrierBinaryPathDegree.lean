import Paper7.NormalBarrierBinaryPathGeometry
/-! The integer degree written in the physical root header bounds every
row and column of that very graph whenever the old integer bounds the
incidences of its old source. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.Geometry
open StatePath BitPath NativeDfsControl.Files
open scoped Classical
theorem row_arity (p:Job) (desc:Word) (old:∀u,(ports p.q.host.endpt u).card≤p.a.graph.delta)
    (v:Fin (Vertices p.a)):
    (Finset.univ.filter (fun i:Fin (Links p.a*2)=>p.left i=v)).card≤(p.original desc).delta:=by
  letI : DecidableEq (Vertex p.a):=Classical.decEq _
  let target:=(vertex p.a).symm v
  have eq_: (Finset.univ.filter (fun i:Fin (Links p.a*2)=>p.left i=v)).card=
      (ports (BitPath.endpoint (b:=Width p.a) p.q.host) target).card:=by
    apply Finset.card_bij (fun i _=>(half p.a).symm i)
    · intro i hi;simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi
      apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,?_⟩
      exact (vertex p.a).injective (by rw [Equiv.apply_symm_apply];exact hi)
    · intro i _ j _ h;exact (half p.a).symm.injective h
    · intro e he;refine ⟨half p.a e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,(half p.a).symm_apply_apply e⟩
      have h:BitPath.endpoint p.q.host e.1 e.2=target:=(Finset.mem_filter.mp he).2
      simp [Job.left,h,target]
  rw [eq_]
  exact degree_bound p.q.host p.separate (bundle_pos _) p.a.graph.delta old target
theorem col_arity (p:Job) (desc:Word) (j:Fin (Links p.a)):
    (Finset.univ.filter (fun i:Fin (Links p.a*2)=>p.right i=j)).card≤(p.original desc).delta:=by
  rw [right_degree]
  have b:=bundle_pos p.a.width
  change 2≤max p.a.graph.delta (3*bundleBits p.a.width)
  omega
end Paper7.NormalBarrier.BinaryPath.Geometry
#print axioms Paper7.NormalBarrier.BinaryPath.Geometry.row_arity
#print axioms Paper7.NormalBarrier.BinaryPath.Geometry.col_arity
