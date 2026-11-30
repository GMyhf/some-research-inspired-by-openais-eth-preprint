import Paper7.MainUniformSparseTree
import Paper7.MainUniformSparseInput

/-! An explicit pending-clause stack visits every node once. Its potential
is the exact number of unvisited tree nodes. Completed terminal masks go
to a separate consecutive record file in reverse visitation order. -/
noncomputable section
namespace Paper7.MainUniform.SparseQueue
open MainSparse SparseCodes
variable {n k:ℕ}
abbrev Bounded (n k:ℕ):={F:Form (Fin n)//widthAtMost F k}
structure Frame (n k:ℕ) where
  fuel : ℕ
  F : Bounded n k
structure Run (n k:ℕ) where
  todo : List (Frame n k)
  done_ : List (Bounded n k)
namespace Frame
def tree (M:ℕ) (f:Frame n k):MainSparse.Tree (Fin n):=SparseCodes.build k M f.fuel f.F.val
def children (M:ℕ) (mp:0<M) (f:Frame n k):Option (Frame n k×Frame n k):=
  match f.fuel with
  | 0=>none
  | d+1=>let p:=candidate (index k f.F.val M)
         if g:violation f.F.val M p.1 p.2 then
           let op:=optimal _ f.F.property mp p (show SparseCodes.choose k f.F.val M=some p from if_pos g)
           let make (b:Bool):Frame n k:=⟨d,⟨child f.F.val p b,width_child f.F.property mp op b⟩⟩
           some (make false,make true)
         else none
theorem shape (M:ℕ) (mp:0<M) (f:Frame n k):
    f.tree M=match f.children M mp with|none=>.leaf f.F.val|some (l,r)=>.branch (l.tree M) (r.tree M):=by
  rcases f with ⟨d,F⟩;cases d with
  | zero=>rfl
  | succ d=>
    let p:=candidate (index k F.val M)
    by_cases g:violation F.val M p.1 p.2 <;>simp [tree,children,SparseCodes.build,SparseCodes.choose,show candidate (index k F.val M)=p from rfl,g]
theorem fuel_below (M:ℕ) (mp:0<M) (f:Frame n k) {l r:Frame n k} (h:f.children M mp=some (l,r)):
    l.fuel<f.fuel ∧ r.fuel<f.fuel:=by
  rcases f with ⟨d,F⟩;cases d with
  | zero=>simp [children] at h
  | succ d=>
    let p:=candidate (index k F.val M)
    by_cases g:violation F.val M p.1 p.2
    · simp [children,show candidate (index k F.val M)=p from rfl,g] at h
      obtain ⟨rfl,rfl⟩:=h;exact ⟨Nat.lt_succ_self _,Nat.lt_succ_self _⟩
    · simp [children,show candidate (index k F.val M)=p from rfl,g] at h
end Frame
namespace Run
def next (M:ℕ) (mp:0<M) (r:Run n k):Run n k:=
  match r.todo with
  | []=>r
  | f::fs=>match f.children M mp with
    | none=>⟨fs,f.F::r.done_⟩
    | some (l,h)=>⟨l::h::fs,r.done_⟩
def pending (M:ℕ) (r:Run n k):ℕ:=(r.todo.map (fun f=>(f.tree M).nodes)).sum
def solution (M:ℕ) (r:Run n k):List (Form (Fin n)):=(r.done_.reverse.map Subtype.val)++r.todo.flatMap (fun f=>(f.tree M).leaves)
theorem nodes_pos (t:MainSparse.Tree (Fin n)):0<t.nodes:=by cases t <;>simp only [MainSparse.Tree.nodes] <;>omega
theorem pending_zero (M:ℕ) (r:Run n k):r.pending M=0↔r.todo=[]:=by
  cases h:r.todo with
  | nil=>simp [pending,h]
  | cons f fs=>simp only [pending,h,List.map_cons,List.sum_cons,List.cons_ne_nil,iff_false];have :=nodes_pos (f.tree M);omega
theorem invariants (M:ℕ) (mp:0<M) (r:Run n k):
    (r.next M mp).pending M=r.pending M-1 ∧ (r.next M mp).solution M=r.solution M ∧
    (r.next M mp).todo.length+(r.next M mp).done_.length≤r.todo.length+r.done_.length+1:=by
  rcases r with ⟨fs,done_⟩;cases fs with
  | nil=>simp [next,pending,solution]
  | cons f fs=>
    have shape:=f.shape M mp
    cases h:f.children M mp with
    | none=>rw [h] at shape;simp [next,h,pending,solution,shape,MainSparse.Tree.nodes,MainSparse.Tree.leaves,List.append_assoc];omega
    | some pair=>rcases pair with ⟨l,t⟩;rw [h] at shape
                 simp [next,h,pending,solution,shape,MainSparse.Tree.nodes,MainSparse.Tree.leaves,List.append_assoc,Nat.add_assoc];omega
def safe (r:Run n k) (D:ℕ):Prop:=∀f∈r.todo,f.fuel≤D
theorem safe_next (M:ℕ) (mp:0<M) {r:Run n k} {D:ℕ} (ok:r.safe D):(r.next M mp).safe D:=by
  rcases r with ⟨fs,done_⟩;cases fs with
  | nil=>exact ok
  | cons f fs=>
    have old:f.fuel≤D:=ok f List.mem_cons_self
    have tail:=fun a (h:a∈fs)=>ok a (List.mem_cons_of_mem _ h)
    cases h:f.children M mp with
    | none=>simpa only [safe,next,h] using tail
    | some data=>
      rcases data with ⟨l,t⟩;have g:=f.fuel_below M mp h
      intro a hit;change a∈(next M mp ⟨f::fs,done_⟩).todo at hit
      simp only [next,h,List.mem_cons] at hit
      rcases hit with rfl|rfl|in_;exact g.1.le.trans old;exact g.2.le.trans old;exact tail _ in_
def iterate (M:ℕ) (mp:0<M) (r:Run n k):ℕ→Run n k
  | 0=>r
  | t+1=>(iterate M mp r t).next M mp
theorem trace (M:ℕ) (mp:0<M) (r:Run n k) (j:ℕ):
    (r.iterate M mp j).pending M=r.pending M-j ∧ (r.iterate M mp j).solution M=r.solution M ∧
    (r.iterate M mp j).todo.length+(r.iterate M mp j).done_.length≤r.todo.length+r.done_.length+j ∧
    ∀D,r.safe D→(r.iterate M mp j).safe D:=by
  induction j with
  | zero=>simp [iterate]
  | succ j ih=>
    have st:=(r.iterate M mp j).invariants M mp
    obtain ⟨a,b,c,d⟩:=ih;change _ ∧ _ ∧ _ ∧ _;simp only [iterate,st.1,a,st.2.1,b,true_and]
    exact ⟨by omega,by omega,fun D ok=>safe_next M mp (d D ok)⟩
end Run
structure Problem (k:ℕ) where
  n : ℕ
  t : ℕ
  source : Bounded n k
namespace Problem
def M (p:Problem k):ℕ:=parameter k p.t
theorem positive (p:Problem k):0<p.M:=Nat.zero_lt_two.trans_le (parameter_test k p.t).1
def D (p:Problem k):ℕ:=depthConstant k p.M*p.n
def root (p:Problem k):Frame p.n k:=⟨p.D,⟨normalize p.source.val,normalized_width p.source.property⟩⟩
def init (p:Problem k):Run p.n k:=⟨[p.root],[]⟩
def state (p:Problem k) (j:ℕ):Run p.n k:=p.init.iterate p.M p.positive j
def rounds (p:Problem k):ℕ:=(SparseCodes.sparsify p.source.val k p.M).nodes
def cap (p:Problem k):ℕ:=4*(p.D+1)*2^(p.n/2^p.t)
theorem fee (p:Problem k) (k2:2≤k):p.rounds≤p.cap:=SparseCodes.nodes _ k p.t k2 p.source.property
theorem live (p:Problem k):0<p.rounds:=Run.nodes_pos _
theorem initial (p:Problem k):p.init.pending p.M=p.rounds:=by simp [init,Run.pending,rounds,root,SparseCodes.sparsify,Frame.tree,D]
theorem terminal (p:Problem k) (j:ℕ):(p.state j).todo=[]↔p.rounds≤j:=by
  rw [←Run.pending_zero p.M,state,(p.init.trace p.M p.positive j).1,p.initial];omega
theorem room (p:Problem k) (j:ℕ):(p.state j).todo.length+(p.state j).done_.length≤1+j ∧ (p.state j).safe p.D:=by
  have v:=p.init.trace p.M p.positive j
  refine ⟨by simpa [init] using v.2.2.1,v.2.2.2 _ ?_⟩
  intro f h
  have eq_:f=p.root:=by simpa [init] using h
  exact eq_ ▸ le_rfl
theorem finished (p:Problem k):
    (p.state p.rounds).done_.reverse.map Subtype.val=(SparseCodes.sparsify p.source.val k p.M).leaves:=by
  have e:= (p.init.trace p.M p.positive p.rounds).2.1
  change (p.state p.rounds).solution p.M=p.init.solution p.M at e
  simpa only [Run.solution,(p.terminal p.rounds).mpr le_rfl,List.flatMap_nil,List.append_nil,init,List.reverse_nil,
    List.map_nil,List.flatMap_cons,List.nil_append] using e
end Problem
end Paper7.MainUniform.SparseQueue
#print axioms Paper7.MainUniform.SparseQueue.Problem.finished
#print axioms Paper7.MainUniform.SparseQueue.Problem.fee
