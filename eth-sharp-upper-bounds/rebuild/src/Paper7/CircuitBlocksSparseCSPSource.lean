import Paper7.CircuitBlocksDeployedRows

/-! The undeduplicated occurrence list is the source of the sparse CSP. Its original
read records use the circuit/owner file format so the existing ordinary graph
printer can read it directly. The suffix contains fixed empty scope markers. -/
namespace Paper7.CircuitBlocks.SparseCSP
open SharedCircuit TruthCNF Placed Boundary Boundary.Deployment

structure Shape where
  w : ℕ
  v : ℕ
  I : ℕ
  name : Fin I → Fin w
  predicate : Fin I → Fin v

def Shape.occurrences (x : Shape) (j : Fin x.v) : List (Fin x.I) :=
  (List.finRange x.I).filter (fun r => decide (x.predicate r = j))
def Shape.scope (x : Shape) (j : Fin x.v) : List (Fin x.w) := (x.occurrences j).map x.name
def Shape.Used (x : Shape) (i : Fin x.w) : Prop := ∃ r, x.name r = i
def Shape.Hits (x : Shape) (i : Fin x.w) (j : Fin x.v) : Prop :=
  ∃ r, x.name r = i ∧ x.predicate r = j

theorem mem_scope (x : Shape) (j : Fin x.v) (i : Fin x.w) : i ∈ x.scope j ↔ x.Hits i j := by
  simp only [Shape.scope,Shape.occurrences,List.mem_map,List.mem_filter,List.mem_finRange,
    true_and,decide_eq_true_eq,Shape.Hits]
  constructor <;> rintro ⟨r,a,b⟩ <;> exact ⟨r,b,a⟩

abbrev Shape.g (x : Shape) := x.I+(x.v+1)
abbrev Shape.b (x : Shape) := x.v+(x.w+1)
def Shape.readAt (x : Shape) (j : Fin x.g) : Option (Fin x.w) :=
  if h : j.val<x.I then some (x.name ⟨j.val,h⟩) else none

def row {I : Type} (r : Option I) : Gate I n := r.elim (.constant true) Gate.input

def readsProgram {I : Type} : {n : ℕ} → (Fin n → Option I) → Program (Gate I) n
  | 0, _ => .empty
  | _+1, f => .push (readsProgram (f ∘ Fin.succ)) (row (f 0))

theorem record_rows {I : Type} {n : ℕ} (f : Fin n → Option I) (j : Fin n) :
    record (readsProgram f) j = row (f j) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · change liftGate Fin.succ (row (f 0)) = row (f 0)
      cases f 0 <;> rfl
    · change liftGate Fin.succ (record (readsProgram (f ∘ Fin.succ)) i) = row (f i.succ)
      rw [ih]
      change liftGate Fin.succ (row (f i.succ)) = row (f i.succ)
      cases f i.succ <;> rfl

def Shape.predicateBlock (x : Shape) (j : Fin x.v) : Fin x.b := j.castAdd (x.w+1)
def Shape.variableBlock (x : Shape) (i : Fin x.w) : Fin x.b := Fin.natAdd x.v i.castSucc
def Shape.marker (x : Shape) : Fin x.b := Fin.natAdd x.v (Fin.last x.w)
def Shape.owners (x : Shape) : Owners x.w x.g x.b :=
  ⟨x.variableBlock, fun j => if h : j.val<x.I then x.predicateBlock (x.predicate ⟨j.val,h⟩) else x.marker⟩
def Shape.program (x : Shape) := readsProgram x.readAt
def Shape.partition (x : Shape) : Partition :=
  ⟨x.w,x.g,x.b,x.owners,x.program,⟨x.I+x.v,by dsimp [Shape.g]; omega⟩,by dsimp [Shape.b,Shape.g]; omega⟩

theorem different (x : Shape) (i : Fin x.w) (j : Fin x.v) : x.variableBlock i ≠ x.predicateBlock j := by
  intro eq
  have h := congrArg Fin.val eq
  change x.v+i.val=j.val at h
  omega

theorem read_input (x : Shape) (i : Fin x.w) (q : Fin x.b) :
    consumer x.owners x.program (.inl i) q=true ↔ ∃ j, x.Hits i j ∧ x.predicateBlock j=q := by
  rw [consuming]
  constructor
  · rintro ⟨_,t,owner,hit⟩
    rw [Shape.program,record_rows] at hit
    by_cases h : t.val<x.I
    · let r : Fin x.I := ⟨t.val,h⟩
      have at_ : x.name r=i := by simpa [Shape.readAt,h,row,reads,r] using hit
      exact ⟨x.predicate r,⟨r,at_,rfl⟩,by simpa [Shape.owners,h,r] using owner⟩
    · simp [Shape.readAt,h,row,reads] at hit
  · rintro ⟨j,⟨r,hn,hj⟩,rfl⟩
    let t := r.castAdd (x.v+1)
    have h : t.val<x.I := r.isLt
    refine ⟨different x i j,t,?_,?_⟩
    · simpa [Shape.owners,h,t] using congrArg x.predicateBlock hj
    · rw [Shape.program,record_rows]
      simpa [Shape.readAt,h,t,row,reads] using hn

theorem no_gate (x : Shape) (t : Fin x.g) : ¬ exported x.owners x.program (.inr t)=true := by
  rw [exports]
  rintro ⟨b,h⟩
  obtain ⟨_,j,_,hit⟩ := (consuming ..).mp h
  rw [Shape.program,record_rows] at hit
  cases e : x.readAt j <;> simp [e,row,reads] at hit

theorem used_input (x : Shape) (i : Fin x.w) : exported x.owners x.program (.inl i)=true ↔ x.Used i := by
  rw [exports]
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨_,⟨r,e,_⟩,_⟩ := (read_input x i b).mp h
    exact ⟨r,e⟩
  · rintro ⟨r,e⟩
    exact ⟨_,(read_input ..).mpr ⟨_,⟨r,e,rfl⟩,rfl⟩⟩

end Paper7.CircuitBlocks.SparseCSP
#print axioms Paper7.CircuitBlocks.SparseCSP.used_input
#print axioms Paper7.CircuitBlocks.SparseCSP.read_input
