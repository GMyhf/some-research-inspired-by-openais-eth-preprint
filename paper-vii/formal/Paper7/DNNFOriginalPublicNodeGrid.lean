import Paper7.DNNFOriginalPublicNodeMemory

/-! A single finite template constructs the entire ordinal stack at
every postorder event. Its only input-dependent gate is the actual
postorder bit at the preceding time. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Memory
open WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter UniformTableau Interpreter
open Formula

def normal (src b N t h j : Term d) : Formula d:=
  .choose (.bit (src.plus t)) (pop b N t h j) (push b N t h j)
def body (src b N t h j : Term d) : Formula d:=
  .branch t zero (init h j) (normal src b N (dec t) h j)

theorem transition (src b N t h j : Term d) (v : Fin d→ℕ) (old : ℤ→Bool) (f : ℕ→Bool)
    (before : src.eval v+N.eval v≤b.eval v) (input : ∀i<N.eval v,old ((src.eval v+i:ℕ):ℤ)=f i)
    (ht : t.eval v<N.eval v) (hj : j.eval v<N.eval v+1) :
    (normal src b N t h j).Yields v (model old (b.eval v) (N.eval v) f)
      (addr (b.eval v) (N.eval v) (t.eval v+1) (h.eval v) (j.eval v))
      (lane (history f (t.eval v+1)) (h.eval v) (j.eval v)):=by
  let dst:=addr (b.eval v) (N.eval v) (t.eval v+1) (h.eval v) (j.eval v)
  have prev : src.eval v+t.eval v<b.eval v:=by omega
  have high : b.eval v≤dst:=by unfold dst addr Cuboid.index;omega
  have observed:=Cuboid.view_before old (b.eval v) (N.eval v+2) (N.eval v+1) (fun u k l=>lane (history f u) k l)
  have key : (Formula.bit (src.plus t)).Yields v (model old (b.eval v) (N.eval v) f) dst (f (t.eval v)) :=
    bit_yields _ _ _ (prev.trans_le high) ((observed _ prev).symm.trans (input _ ht))
  rw [history,lane_after]
  exact choose_yields _ _ _ key (pop_value b N t h j v old f _ _ ht.le hj) (push_value b N t h j v old f _ _ ht.le hj)

theorem cell_value (src b N t h j : Term d) (v : Fin d→ℕ) (old : ℤ→Bool) (f : ℕ→Bool)
    (before : src.eval v+N.eval v≤b.eval v) (input : ∀i<N.eval v,old ((src.eval v+i:ℕ):ℤ)=f i)
    (ht : t.eval v≤N.eval v) (hj : j.eval v<N.eval v+1) :
    (body src b N t h j).Yields v (model old (b.eval v) (N.eval v) f)
      (addr (b.eval v) (N.eval v) (t.eval v) (h.eval v) (j.eval v))
      (lane (history f (t.eval v)) (h.eval v) (j.eval v)):=by
  apply branch_yields
  · intro e;change t.eval v=0 at e;rw [e]; exact first h j v _ _
  · intro ne
    change t.eval v≠0 at ne
    have dec_ : (dec t).eval v=t.eval v-1:=rfl
    have pos : (dec t).eval v+1=t.eval v:=by rw [dec_];omega
    have previous_ : (dec t).eval v<N.eval v:=by rw [dec_];omega
    simpa only [pos] using transition src b N (dec t) h j v old f before input previous_ hj

def slab (b N : Term d) : Cuboid.Grid d:=⟨b,inc N,levels N,width N⟩
def template (src b N : Term d):=body src.up.up.up b.up.up.up N.up.up.up (Cuboid.tick d) (Cuboid.level d) (Cuboid.column d)
def limit (b N : Term d):=b.plus ((inc N).times ((levels N).times (width N)))
def program (src b N : Term d):=(Cuboid.table (slab b N) (template src b N)).compile (limit b N)

theorem checks (src b N : Term d) (v : Fin d→ℕ) (old : ℤ→Bool) (f : ℕ→Bool)
    (before : src.eval v+N.eval v≤b.eval v) (input : ∀i<N.eval v,old ((src.eval v+i:ℕ):ℤ)=f i)
    (t h j : ℕ) (ht : t<N.eval v+1) (hh : h<N.eval v+2) (hj : j<N.eval v+1) :
    correctAt (model old (b.eval v) (N.eval v) f)
      ⟨addr (b.eval v) (N.eval v) t h j,(template src b N).tree (Cuboid.env v t h j)⟩:=by
  let ev:=Cuboid.env v t h j
  obtain ⟨atT,atH,atJ⟩:=Cuboid.selections v t h j
  have result_:=cell_value src.up.up.up b.up.up.up N.up.up.up (Cuboid.tick d) (Cuboid.level d)
    (Cuboid.column d) ev old f (by simpa only [ev,Cuboid.raised] using before)
    (by simpa only [ev,Cuboid.raised] using input) (by simpa only [ev,atT,Cuboid.raised] using Nat.le_of_lt_succ ht)
    (by simpa only [ev,atJ,Cuboid.raised] using hj)
  simp only [ev,Cuboid.raised,atT,atH,atJ] at result_
  exact ⟨result_.1,result_.2.trans (read_cell old _ _ f t h j hh hj).symm⟩

theorem stored (src b N : Term d) (v : Fin d→ℕ) (old : ℤ→Bool) (f : ℕ→Bool)
    (before : src.eval v+N.eval v≤b.eval v) (input : ∀i<N.eval v,old ((src.eval v+i:ℕ):ℤ)=f i) :
    agree ((limit b N).eval v) (rows 0 old ((program src b N).rows v)) (model old (b.eval v) (N.eval v) f):=by
  have all_:=Cuboid.memory (slab b N) (template src b N) v (limit b N) old (model old (b.eval v) (N.eval v) f)
  have lim : (limit b N).eval v=b.eval v+(N.eval v+1)*((N.eval v+2)*(N.eval v+1)):=by
    simp only [limit,Term.plus,Term.eval,Bin.eval,Term.times_value,inc,levels,width]
  rw [lim]
  apply all_
  · rw [lim];rfl
  · exact Cuboid.view_before old (b.eval v) (N.eval v+2) (N.eval v+1) _ 
  · intro t ht h hh j hj;exact checks src b N v old f before input t h j ht hh hj
end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Memory
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Memory.stored
