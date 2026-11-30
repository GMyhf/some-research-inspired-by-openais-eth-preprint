import ChainLoopCallback
import SharpFixedGadgets

/-! Whole actual engine for one equality chain. The changing tape state is
charged by a conserved bit mass which accounts for copying each internal
key twice. This does not assume an unbounded stack audit or an output cap. -/
namespace SharpETH.Fixed.Producer
noncomputable section
open Paper7 NativeDfsControl.Files
open SharpUpper.Canonical.Loop

private theorem frlen (x y : Word) : (pair x y).length = 2*x.length+y.length+1 := by
  simp [pair,Paper7.CircuitLanguages.Relativized.Counter.Tagged.pairWord,
    Paper7.CircuitLanguages.Fields.unary]
  omega

def rowMass (l : List Word) : Nat := (l.map List.length).sum

theorem serial_mass (l : List Word) : (serial l).length = 2*rowMass l+l.length := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [serial_cons,frlen,ih]
    simp only [rowMass,List.map_cons,List.sum_cons,List.length_cons]
    omega

def ChainState.legal (s : ChainState) : Prop := s.todo=[] ∨ s.todo.length+3 ≤ s.ext.length

def ChainState.volume (s : ChainState) : Nat :=
  (serial s.ext).length+2*(serial s.todo).length+rowMass s.done_

theorem chain_step_legal (s : ChainState) (h : s.legal) : s.step.legal := by
  rcases s with ⟨ext,todo,acc⟩
  cases todo with
  | nil => exact Or.inl rfl
  | cons w ws =>
    cases ext with
    | nil => rcases h with h|h <;> simp_all
    | cons x zs =>
      cases zs with
      | nil => rcases h with h|h <;> simp_all
      | cons y ys =>
        right
        rcases h with h|h
        · simp at h
        · change ws.length+1+3 ≤ ys.length+1+1 at h
          change ws.length+3 ≤ ys.length+1
          omega

theorem chain_mass_preserved (s : ChainState) (h : s.legal) :
    s.step.volume=s.volume := by
  rcases s with ⟨ext,todo,acc⟩
  cases todo with
  | nil =>
    simp [ChainState.step,ChainState.emit,ChainState.volume,rowMass,serial,SharpUpper.Canonical.serial,Nat.add_comm]
  | cons w ws =>
    cases ext with
    | nil => rcases h with h|h <;> simp_all
    | cons x zs =>
      cases zs with
      | nil => rcases h with h|h <;> simp_all
      | cons y ys =>
        change (serial (w::ys)).length+2*(serial ws).length+
            rowMass (acc++[serial [x,y,w]]) =
          (serial (x::y::ys)).length+2*(serial (w::ws)).length+rowMass acc
        simp only [rowMass,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,
          serial_cons,frlen]
        have hz : (serial ([] : List Word)).length=0 := rfl
        omega

def iterateChain (s : ChainState) : Nat → ChainState
  | 0 => s
  | j+1 => iterateChain s.step j

theorem chain_next (s : ChainState) (j : Nat) :
    iterateChain s (j+1)=(iterateChain s j).step := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => exact ih s.step

theorem chain_invariants (s : ChainState) (h : s.legal) (j : Nat) :
    (iterateChain s j).legal ∧ (iterateChain s j).volume=s.volume ∧
    (iterateChain s j).todo.length=s.todo.length-j ∧
    (iterateChain s j).done_.length=s.done_.length+j := by
  induction j with
  | zero => exact ⟨h,rfl,by simp [iterateChain],by simp [iterateChain]⟩
  | succ j ih =>
    obtain ⟨legal,vol,remaining,out⟩ := ih
    rw [chain_next]
    refine ⟨chain_step_legal _ legal,(chain_mass_preserved _ legal).trans vol,?_,?_⟩
    · change (iterateChain s j).todo.tail.length=s.todo.length-(j+1)
      rw [List.length_tail,remaining]
      omega
    · change ((iterateChain s j).done_++[_]).length=s.done_.length+(j+1)
      simp only [List.length_append,List.length_cons,List.length_nil,out,Nat.zero_add,Nat.add_assoc]

theorem completed_chain_rows (s : ChainState) (h : s.legal) :
    (iterateChain s (s.todo.length+1)).done_ =
      s.done_++(chainScopes s.ext s.todo).map serial := by
  rcases s with ⟨ext,todo,acc⟩
  induction todo generalizing ext acc with
  | nil => simp [iterateChain,ChainState.step,ChainState.emit,chainScopes]
  | cons w ws ih =>
    cases ext with
    | nil => rcases h with h|h <;> simp_all
    | cons x zs =>
      cases zs with
      | nil => rcases h with h|h <;> simp_all
      | cons y ys =>
        let init : ChainState := ⟨x::y::ys,w::ws,acc⟩
        have follow := chain_step_legal init h
        change (iterateChain ⟨w::ys,ws,acc++[serial [x,y,w]]⟩ (ws.length+1)).done_ = _
        have ok : (ChainState.mk (w::ys) ws (acc++[serial [x,y,w]])).legal := follow
        rw [ih _ _ ok]
        simp [chainScopes,List.append_assoc]

structure ChainJob where
  ext : List Word
  todo : List Word
  valid : todo=[] ∨ todo.length+3≤ext.length

def ChainJob.source (a : ChainJob) := pair (serial a.ext) (serial a.todo)
def ChainJob.initial (a : ChainJob) : ChainState := ⟨a.ext,a.todo,[]⟩

/-- Actual compiled whole equality chain from its real generated external
and internal key banks; result is the exact framed chainScopes rows. -/
theorem full_chain_file :
    Computes ChainJob.source (fun a=>serial ((chainScopes a.ext a.todo).map serial)) := by
  let N : ChainJob → Nat := fun a=>a.todo.length+1
  let s : ChainJob → Nat → ChainState := fun a j=>iterateChain a.initial j
  let state : ChainJob → Nat → Word := fun a j=>(s a j).encode
  have legal (a : ChainJob) : a.initial.legal := a.valid
  have len (a : ChainJob) : a.todo.length≤ (state a 0).length := by
    change a.todo.length≤(pair (serial a.ext) (pair (serial a.todo) (serial []))).length
    rw [frlen,frlen,serial_mass a.todo]
    omega
  have callback :
      Computes (fun z : Σ a : ChainJob,Fin (N a)=>false::state z.1 z.2.val)
        (fun z=>decide (z.2.val+1=N z.1)::state z.1 (z.2.val+1)) := by
    let f := fun z : Σ a : ChainJob,Fin (N a)=>s z.1 z.2.val
    apply (already_counted_chain_step.reindex f).congr
    intro z
    have rem := (chain_invariants z.1.initial (legal z.1) z.2.val).2.2.1
    have t0 : (s z.1 z.2.val).todo.isEmpty = decide (z.2.val+1=N z.1) := by
      have eq : (s z.1 z.2.val).todo=[] ↔ z.2.val+1=N z.1 := by
        rw [←List.length_eq_zero_iff]
        change (iterateChain z.1.initial z.2.val).todo.length=0 ↔ _
        rw [rem]
        have hz:=z.2.isLt
        dsimp [ChainJob.initial,N] at *
        omega
      change _=_
      rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq]
      exact eq
    have next : s z.1 (z.2.val+1)=(s z.1 z.2.val).step := chain_next ..
    change (s z.1 z.2.val).todo.isEmpty::(s z.1 z.2.val).step.encode =
      decide (z.2.val+1=N z.1)::(s z.1 (z.2.val+1)).encode
    rw [t0,next]
  have cap (a : ChainJob) (j : Nat) (jj : j≤N a) :
      (state a j).length ≤ 8*((state a 0).length+1) := by
    obtain ⟨_,mass,_,out⟩ := chain_invariants a.initial (legal a) j
    change (s a j).volume=a.initial.volume at mass
    have out' : (s a j).done_.length=j := by simpa [ChainJob.initial] using out
    have init : a.initial.volume≤(state a 0).length := by
      change (serial a.ext).length+2*(serial a.todo).length+rowMass [] ≤
        (pair (serial a.ext) (pair (serial a.todo) (serial []))).length
      rw [frlen,frlen]
      simp [rowMass]
      omega
    have r : (state a j).length ≤ 2*(s a j).volume+j+2 := by
      change (pair (serial (s a j).ext) (pair (serial (s a j).todo) (serial (s a j).done_))).length≤_
      rw [frlen,frlen,serial_mass (s a j).done_,out']
      unfold ChainState.volume
      omega
    have h := len a
    dsimp [N] at jj
    omega
  have loop := computes_trajectory N state (fun _=>Nat.zero_lt_succ _) (B:=8) (e:=1)
    (fun a=>by rw [pow_one]; have h:=len a; dsimp [N];omega)
    (fun a j hj=>by simpa only [pow_one] using cap a j hj) callback
  let p := copy ChainJob.source
  have first : Prints ChainJob.source (fun a=>state a 0) :=
    p.first.both (p.second.both (constant ChainJob.source []))
  have cut := (copy (fun a=>state a (N a))).second.second
  apply (first.computes.then_ (loop.then_ cut.computes)).congr
  intro a
  change serial (iterateChain a.initial (a.initial.todo.length+1)).done_ = _
  rw [completed_chain_rows a.initial (legal a)]
  rfl

#print axioms chain_mass_preserved
#print axioms completed_chain_rows
#print axioms full_chain_file
end
end SharpETH.Fixed.Producer
