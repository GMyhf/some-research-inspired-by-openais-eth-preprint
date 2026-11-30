import Paper7.DNNFOriginalPublicRawTransitions

/-! Each original packet dispatches exactly its geometry statement.
All payload digits and signs move the physical source head. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call

theorem skipped_list (g : Scan.Item→Stmt Z k) (m : Mode) (a d : ℕ) (s : Store Z k) (bs : List Bool) :
    Fold.Pass (program g) (running m (bs.length+d) a s) (bs.map .bit) (3*bs.length) (running m d a s):=by
  induction bs with
  | nil=>simpa using Fold.Pass.nil (code:=program g) (running m d a s)
  | cons b bs ih=>
    have h:=Fold.Pass.cons (skipped g m b (bs.length+d) a s) ih
    simpa only [List.length_cons,List.map_cons,Nat.succ_add,Nat.mul_succ,show 2+1+3*bs.length=3*bs.length+3 from by omega] using h

theorem single_step (g : Scan.Item→Stmt Z k) (m m' : Mode) (b : Bool) (a : ℕ) (ts : List Bool)
    (r : Geometry.Token) (sk : Skip) (next : transition m b=⟨m',some r,sk⟩) (count : sk.amount a=ts.length)
    {s t : Store Z k} {n : ℕ} (work : Does (g (.token r)) s n t) :
    ∃u,u≤n+1+(b::ts).length*(7*a+30) ∧ Fold.Pass (program g) (running m 0 a s) ((b::ts).map .bit) u (running m' 0 a t):=by
  obtain ⟨u,hu,h⟩:=classified g m b a (n:=n) (s:=s) (t:=t) (by rw [next];exact work)
  rw [next] at h
  change Does _ _ _ (running m' (sk.amount a) a t) at h
  rw [count] at h
  have rest:=skipped_list g m' a 0 t ts
  simp only [Nat.add_zero] at rest
  refine ⟨_,?_,Fold.Pass.cons h rest⟩
  have cheap:=Nat.mul_le_mul_left ts.length (show 3≤7*a+30 from by omega)
  rw [List.length_cons,Nat.succ_mul ts.length];omega

theorem pair_step (g : Scan.Item→Stmt Z k) (a : ℕ) (b : Bool) {s t : Store Z k} {n : ℕ} (work : Does (g (.token (.pair b))) s n t) :
    ∃u,u≤n+1+2*(7*a+30) ∧ Fold.Pass (program g) (running .tree 0 a s) [.bit true,.bit b] u (running (if b then .bag else .tree) 0 a t):=by
  obtain ⟨v,hv,first_⟩:=classified g .tree true a (n:=1) (s:=s) (t:=s) ⟨rfl,rfl⟩
  obtain ⟨w,hw,second_⟩:=single_step g .kind (if b then .bag else .tree) b a [] (.pair b) .none rfl rfl work
  refine ⟨_,?_,Fold.Pass.cons first_ second_⟩
  simp only [List.length_cons,List.length_nil] at hw
  omega

theorem event_time (g : Scan.Item→Stmt Z k) {p : Packet a} (ev : Event m p m') {s t : Store Z k} {n : ℕ}
    (work : Does (g (.token (tag p))) s n t) :
    ∃u,u≤n+1+(original p).length*(7*a+30) ∧ Fold.Pass (program g) (running m 0 a s) ((original p).map .bit) u (running m' 0 a t):=by
  cases ev with
  | branch=>exact pair_step g a false work
  | leaf=>exact pair_step g a true work
  | endTree=>exact single_step g .tree .formula false a [] _ .none rfl rfl work
  | name f=>exact single_step g .bag .bag true a (List.ofFn f) _ .name rfl (by simp [Skip.amount]) work
  | endBag=>exact single_step g .bag .tree false a [] _ .none rfl rfl work
  | row=>exact single_step g .formula .clause true a [] _ .none rfl rfl work
  | endFormula=>exact single_step g .formula .done false a [] _ .none rfl rfl work
  | literal f b=>exact single_step g .clause .clause true a (List.ofFn f++[b]) _ .literal rfl (by simp [Skip.amount]) work
  | endClause=>exact single_step g .clause .formula false a [] _ .none rfl rfl work

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw.event_time
