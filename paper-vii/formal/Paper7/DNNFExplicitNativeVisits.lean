import Paper7.DNNFExplicitNativeCarrier

/-! Count occurrences with multiplicity on the printed list. A fixed
label is a permutation before its loops are deleted, so each vertex
has at most four left ends and four right ends of retained rows. -/
namespace Paper7.DNNF.Explicit.NativeLayout
open PinnedFile Finset
open scoped BigOperators
variable (N:ℕ) [NeZero N]
theorem printed_arcs:(Printed.entries N).map (Printed.edge N)=(vertices N).flatMap (Printed.stepEdges N):=by
  rw [vertex_grid N (Printed.stepEdges N)]
  simp only [Printed.entries,List.map_flatMap,eachPoint]
  apply List.flatMap_congr;intro x hx;apply List.flatMap_congr;intro y hy
  exact Printed.point_mapped N x y (List.mem_range.mp hx) (List.mem_range.mp hy)

theorem vertex_sum (g:Square N→ℕ):((vertices N).map g).sum=∑v,g v:=by
  let q:=vname N
  have ids:(vertices N).map q=List.finRange (N*N):=native_order N
  have ordered:(vertices N).map g=List.ofFn (fun i:Variable N=>g (q.symm i)):=by
    rw [List.ofFn_eq_map,←ids,List.map_map]
    apply List.map_congr_left;intro v _;simp
  rw [ordered,List.sum_ofFn];exact q.symm.sum_comp g

theorem tag_sum (g:Bool⊕Bool→ℕ):(Printed.tags.map g).sum=∑j,g j:=by
  simp only [Printed.tags,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Fintype.sum_sum_type,Fintype.sum_bool]
  omega

theorem tally_flat (xs:List X) (f:X→List Y) (z:Y→ℕ):
    ((xs.flatMap f).map z).sum=(xs.map (fun a=>((f a).map z).sum)).sum:=by
  induction xs with | nil=>rfl | cons a xs ih=>simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

theorem tally (z:Square N×Square N→ℕ):
    (∑e:Arc N,z (Printed.edge N (Printed.entries N)[e]))=
      ∑v:Square N,∑j:Bool⊕Bool,if fourGenerator N j v=v then 0 else z (v,fourGenerator N j v):=by
  let es:=Printed.entries N
  have eq:List.ofFn (fun e:Arc N=>z (Printed.edge N es[e]))=(es.map (Printed.edge N)).map z:=by
    rw [List.map_map,←List.ofFn_getElem_eq_map];rfl
  rw [←List.sum_ofFn,eq,show es.map (Printed.edge N)=(vertices N).flatMap (Printed.stepEdges N) from printed_arcs N,
    tally_flat,vertex_sum]
  apply sum_congr rfl;intro v _
  rw [Printed.stepEdges,tally_flat,←tag_sum]
  apply congrArg List.sum;apply List.map_congr_left;intro j _
  by_cases h:fourGenerator N j v=v <;>simp [h]

def action (b:Bool) (j:Bool⊕Bool):Equiv.Perm (Square N):=
  if b then fourGenerator N j else Equiv.refl _
def lastSide (b:Bool) (a:Square N×Square N):=if b then a.2 else a.1
omit [NeZero N] in
theorem chosen (b:Bool) (v:Square N) (j:Bool⊕Bool):lastSide N b (v,fourGenerator N j v)=action N b j v:=by
  cases b <;>rfl

theorem port_weight (u:Variable N) (b:Bool):
    (∑e:Arc N,if endpoint N e b=u then 1 else 0:ℕ)≤4:=by
  classical
  let z:=fun e:Square N×Square N=>if vname N (lastSide N b e)=u then 1 else 0
  have eq (e:Arc N):z (Printed.edge N (Printed.entries N)[e])=(if endpoint N e b=u then 1 else 0):=by cases b <;>rfl
  rw [←show (∑e:Arc N,z (Printed.edge N (Printed.entries N)[e]))=
    (∑e:Arc N,if endpoint N e b=u then 1 else 0) from sum_congr rfl (fun e _=>eq e),tally]
  calc
    _≤∑v:Square N,∑j:Bool⊕Bool,if (vname N) (action N b j v)=u then 1 else 0:=by
      apply sum_le_sum;intro v _;apply sum_le_sum;intro j _
      dsimp only [z];rw [chosen]
      split <;>omega
    _=4:=by
      rw [sum_comm]
      have one (j:Bool⊕Bool):(∑v:Square N,if vname N (action N b j v)=u then 1 else 0:ℕ)=1:=by
        let f:Square N≃Variable N:=(action N b j).trans (vname N)
        change (∑v:Square N,if f v=u then 1 else 0:ℕ)=1
        simp only [Equiv.apply_eq_iff_eq_symm_apply,Finset.sum_ite_eq',mem_univ,if_true]
      simp [one]

end Paper7.DNNF.Explicit.NativeLayout
#print axioms Paper7.DNNF.Explicit.NativeLayout.port_weight
