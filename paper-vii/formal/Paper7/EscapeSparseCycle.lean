import Paper7.SparseHamiltonian
import Paper7.AlgebraPermissionBridgeReach

/-! On a support of at most N arcs, full-word zero flags determine a
numeric adjacency graph. Test its two directed degree conditions and
rooted reachability; on acceptance multiply every nonzero arc. -/
namespace Paper7.EscapeSparse
open MatchingPermutation PermanentEncoding PermissionBridgeReach
open scoped BigOperators Classical
variable {n:ℕ} {R:Type} [CommRing R]

def passes (g:Fin n→Fin n→Bool) (a:Fin n):Prop:=
  (∀i,∃!j,g i j=true) ∧ (∀j,∃!i,g i j=true) ∧ ∀j,j∈component g a

noncomputable def supportGraph (G:Fin n→Fin n→Bool) (w:Fin n×Fin n→R) (u v:Fin n):Bool:=
  G u v && decide (w (u,v)≠0)

theorem outgoing (G:Fin n→Fin n→Bool) (w:Fin n×Fin n→R) (u:Fin n):
    (∃!v,supportGraph G w u v=true) ↔ ∃!e:Edge G,src G e=u ∧ w e.val≠0:=by
  constructor
  · rintro ⟨v,h,unique⟩
    have hh:=Bool.and_eq_true_iff.mp h
    refine ⟨⟨(u,v),hh.1⟩,⟨rfl,of_decide_eq_true hh.2⟩,?_⟩
    rintro ⟨⟨x,y⟩,mem⟩ ⟨rfl,ny⟩
    apply Subtype.ext
    exact congrArg (fun j:Fin n=>(x,j)) (unique y (Bool.and_eq_true_iff.mpr ⟨mem,decide_eq_true ny⟩))
  · rintro ⟨⟨⟨x,v⟩,mem⟩,⟨rfl,nonzero⟩,unique⟩
    refine ⟨v,Bool.and_eq_true_iff.mpr ⟨mem,decide_eq_true nonzero⟩,?_⟩
    intro y live
    have hh:=Bool.and_eq_true_iff.mp live
    exact congrArg (fun e:Edge G=>e.val.2) (unique ⟨(x,y),hh.1⟩ ⟨rfl,of_decide_eq_true hh.2⟩)

theorem incoming_ (G:Fin n→Fin n→Bool) (w:Fin n×Fin n→R) (v:Fin n):
    (∃!u,supportGraph G w u v=true) ↔ ∃!e:Edge G,dst G e=v ∧ w e.val≠0:=by
  constructor
  · rintro ⟨u,h,unique⟩
    have hh:=Bool.and_eq_true_iff.mp h
    refine ⟨⟨(u,v),hh.1⟩,⟨rfl,of_decide_eq_true hh.2⟩,?_⟩
    rintro ⟨⟨x,y⟩,mem⟩ ⟨rfl,nx⟩
    apply Subtype.ext
    exact congrArg (fun i:Fin n=>(i,y)) (unique x (Bool.and_eq_true_iff.mpr ⟨mem,decide_eq_true nx⟩))
  · rintro ⟨⟨⟨u,y⟩,mem⟩,⟨rfl,nonzero⟩,unique⟩
    refine ⟨u,Bool.and_eq_true_iff.mpr ⟨mem,decide_eq_true nonzero⟩,?_⟩
    intro x live
    have hh:=Bool.and_eq_true_iff.mp live
    exact congrArg (fun e:Edge G=>e.val.1) (unique ⟨(x,y),hh.1⟩ ⟨rfl,of_decide_eq_true hh.2⟩)

theorem reach_cycle (g:Fin n→Fin n→Bool) (a:Fin n) (σ:Equiv.Perm (Fin n))
    (edge:∀u v,g u v=true↔σ u=v):
    (∀v,v∈component g a) ↔ σ.IsCycleOn Set.univ:=by
  constructor
  · intro all_
    have orbit (v:Fin n):σ.SameCycle a v:=by
      have path:=(exact_ g a v).mp (all_ v)
      induction path with
      | refl=>exact Equiv.Perm.SameCycle.refl ..
      | tail _ step ih=>exact ih.trans ⟨1,by simpa using (edge ..).mp step⟩
    refine ⟨?_,fun u _ v _=>(orbit u).symm.trans (orbit v)⟩
    exact ⟨fun _ _=>trivial,fun _ _ _ _ h=>σ.injective h,fun v _=>⟨σ.symm v,trivial,σ.apply_symm_apply v⟩⟩
  · intro cycle v
    have visited (j:ℕ):(σ^j) a∈component g a:=by
      induction j with
      | zero=>simpa using root g a
      | succ j ih=>
        rw [pow_succ',Equiv.Perm.mul_apply]
        exact closed g a ih ((edge ..).mpr rfl)
    simpa only [HamiltonianClock.orbit_position σ a cycle v] using visited (HamiltonianClock.position σ a cycle v)

theorem adjacent (G:Fin n→Fin n→Bool) (w:Fin n×Fin n→R) (z:Edge G→Bool)
    (hz:∀e,z e=true↔w e.val≠0) (cov:Cover (src G) (dst G) z) (u v:Fin n):
    supportGraph G w u v=true ↔ perm (src G) (dst G) z cov u=v:=by
  let e:=chosen (src G) (dst G) z cov u
  have he:src G e=u ∧ z e=true:=chosen_spec (src G) (dst G) z cov u
  change _↔dst G e=v
  constructor
  · intro live
    have h:=Bool.and_eq_true_iff.mp live
    have haveE:chosen (src G) (dst G) z cov u=⟨(u,v),h.1⟩:=
      (chosen_unique _ _ _ cov u _ ⟨rfl,(hz _).mpr (of_decide_eq_true h.2)⟩).symm
    change dst G (chosen (src G) (dst G) z cov u)=v
    rw [haveE];rfl
  · intro hv
    have xy:e.val=(u,v):=Prod.ext he.1 hv
    have live:G e.val.1 e.val.2=true:=e.property
    have nz: w e.val≠0:=(hz e).mp he.2
    rw [xy] at live nz
    exact Bool.and_eq_true_iff.mpr ⟨live,decide_eq_true nz⟩

theorem accepts (G:Fin n→Fin n→Bool) (a:Fin n) (w:Fin n×Fin n→R):
    (MatchingCircuit.hamiltonian (src G) (GraphEdgeLists.out G) (GraphEdgeLists.incoming G) a).eval
      (SparseHamiltonian.selected (fun e:Edge G=>w e.val))=true ↔ passes (supportGraph G w) a:=by
  let z:=SparseHamiltonian.selected (fun e:Edge G=>w e.val)
  have hz (e:Edge G):z e=true ↔ w e.val≠0:=by simp [z,SparseHamiltonian.selected]
  have cov:Cover (src G) (dst G) z ↔ (∀u,∃!v,supportGraph G w u v=true) ∧ (∀v,∃!u,supportGraph G w u v=true):=by
    simp only [Cover,hz,outgoing,incoming_]
  rw [MatchingCircuit.hamiltonian_correct _ (dst G) _ _ (GraphEdgeLists.mem_out G) (GraphEdgeLists.mem_incoming G)]
  change (∃h:Cover _ _ z,_)↔_
  constructor
  · rintro ⟨hc,cy⟩
    exact ⟨(cov.mp hc).1,(cov.mp hc).2,(reach_cycle _ a _ (adjacent G w z hz hc)).mpr cy⟩
  · rintro ⟨ho,hi,all_⟩
    let hc:=cov.mpr ⟨ho,hi⟩
    exact ⟨hc,(reach_cycle _ a _ (adjacent G w z hz hc)).mp all_⟩

noncomputable def numerical (G:Fin n→Fin n→Bool) (a:Fin n) (w:Fin n×Fin n→R):R:=
  if passes (supportGraph G w) a then ∏e:Fin n×Fin n,if supportGraph G w e.1 e.2 then w e else 1 else 0

theorem polynomial (G:Fin n→Fin n→Bool) (a:Fin n) (w:Fin n×Fin n→R)
    (sparse:(SparseHamiltonian.support (fun e:Edge G=>w e.val)).card≤n):
    numerical G a w=HamiltonianPolynomial.polynomial G w:=by
  rw [←SparseHamiltonian.graph_value G a w sparse,SparseHamiltonian.evaluate,numerical]
  by_cases h:passes (supportGraph G w) a
  · rw [if_pos h,if_pos ((accepts G a w).mpr h)]
    let f (e:Fin n×Fin n):=if w e=0 then 1 else w e
    change _=∏e:Edge G,f e.val
    rw [←Finset.prod_subtype (p:=fun e:Fin n×Fin n=>G e.1 e.2=true)
      (Finset.univ.filter (fun e:Fin n×Fin n=>G e.1 e.2=true)) (by simp) f,Finset.prod_filter]
    apply Finset.prod_congr rfl;intro e _
    by_cases live:G e.1 e.2=true <;> by_cases zero:w e=0 <;> simp [f,supportGraph,live,zero]
  · rw [if_neg h,if_neg (fun test=>h ((accepts G a w).mp test))]

theorem indexed (G:Fin n→Fin n→Bool) (a:Fin n) (w:Fin n×Fin n→R) (index:Edge G→ℕ)
    (sum: (∑e,index e)≤n) (zero:∀e,index e=0→w e.val=0):
    numerical G a w=HamiltonianPolynomial.polynomial G w:=
  polynomial G a w ((SparseHamiltonian.support_from_indices _ index zero).trans sum)

end Paper7.EscapeSparse
#print axioms Paper7.EscapeSparse.indexed
