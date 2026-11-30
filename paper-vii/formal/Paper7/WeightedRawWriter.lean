import Paper7.WeightedRawWidth

/-! Bit-level clause emission for the circuit actually built from the source.
The writer pays each source-name scan, predecessor ripple, record delimiter,
and copied address bit. Old clauses are never repeatedly renamed. -/

namespace Paper7.WeightedRaw.Writer
open BitStream DefinitionalCNF SharedCircuit

def inputCount (p : Input) : ℕ := p.1.length+totalWidth p
def inputWidth (p : Input) : ℕ := addressWidth (inputCount p)
def addressBudget (p : Input) (W : ℕ) : ℕ := 50*(p.1.length+1)*(inputWidth p+W+1)

def atom (p : Input) (W : ℕ) (offset : Tape) {n : ℕ} :
    WeightedCNF.Input (width p) ⊕ Fin n → Tape → Run
  | .inl i,tail =>
    let a := Addresses.name p (inputWidth p) i
    ⟨false::(a.tape++tail),a.reads+a.writes+a.gates+2*a.tape.length+2⟩
  | .inr j,tail =>
    let a := runRipple W offset (low W j.val []) false tail
    ⟨true::a.tape,a.reads+a.writes+a.gates+3*W+2⟩

theorem atom_tape (p : Input) (W : ℕ) (offset : Tape) {n : ℕ}
    (v : WeightedCNF.Input (width p) ⊕ Fin n) (tail : Tape) :
    (atom p W offset v tail).tape =
      GateStream.emitAddress ((address (inputCount p)).via (SerializedWeights.inputs (width p))) W offset v tail := by
  cases v with
  | inl i => rw [atom,Addresses.name_tape,Addresses.low_append]; rfl
  | inr j => rw [atom,ripple_trace]; rfl

theorem atom_work (p : Input) (W : ℕ) (offset : Tape) {n : ℕ}
    (v : WeightedCNF.Input (width p) ⊕ Fin n) (tail : Tape) :
    (atom p W offset v tail).work ≤ addressBudget p W := by
  cases v with
  | inl i =>
    have a := Addresses.name_cost p (inputWidth p) i
    have b : (Addresses.name p (inputWidth p) i).tape.length = inputWidth p := by
      rw [Addresses.name_tape,low_length,List.length_nil,Nat.add_zero]
    change _+2*_+2 ≤ _
    rw [b]
    unfold addressBudget
    nlinarith
  | inr j =>
    rw [atom,ripple_trace]
    unfold addressBudget
    dsimp only
    nlinarith

def clause (p : Input) (W : ℕ) (offset : Tape) {n : ℕ} :
    Clause (WeightedCNF.Input (width p) ⊕ Fin n) → Tape → Run
  | [],tail => ⟨false::tail,1⟩
  | (v,b)::ls,tail =>
    let t := clause p W offset ls tail
    let a := atom p W offset v (b::t.tape)
    ⟨true::a.tape,t.work+a.work+4⟩

theorem clause_tape (p : Input) (W : ℕ) (offset : Tape) {n : ℕ}
    (C : Clause (WeightedCNF.Input (width p) ⊕ Fin n)) (tail : Tape) :
    (clause p W offset C tail).tape = GateStream.prependClause
      (GateStream.emitAddress ((address (inputCount p)).via (SerializedWeights.inputs (width p))) W offset) C tail := by
  induction C with
  | nil => rfl
  | cons l C ih => rw [clause,atom_tape,ih]; rfl

theorem clause_work (p : Input) (W : ℕ) (offset : Tape) {n : ℕ}
    (C : Clause (WeightedCNF.Input (width p) ⊕ Fin n)) (tail : Tape) :
    (clause p W offset C tail).work ≤ C.length*(addressBudget p W+4)+1 := by
  induction C with
  | nil => simp [clause]
  | cons l C ih =>
    have a := atom_work p W offset l.1 (l.2::(clause p W offset C tail).tape)
    change _+_+4 ≤ _
    rw [List.length_cons,Nat.add_mul]
    omega

def rows (p : Input) (W : ℕ) (offset : Tape) {n : ℕ} :
    CNF (WeightedCNF.Input (width p) ⊕ Fin n) → Tape → Run
  | [],tail => ⟨tail,1⟩
  | C::F,tail =>
    let t := rows p W offset F tail
    let a := clause p W offset C t.tape
    ⟨true::a.tape,t.work+a.work+2⟩

theorem rows_tape (p : Input) (W : ℕ) (offset : Tape) {n : ℕ}
    (F : CNF (WeightedCNF.Input (width p) ⊕ Fin n)) (tail : Tape) :
    (rows p W offset F tail).tape = GateStream.chunks
      (GateStream.emitAddress ((address (inputCount p)).via (SerializedWeights.inputs (width p))) W offset) F tail := by
  induction F with
  | nil => rfl
  | cons C F ih => rw [rows,clause_tape,ih]; rfl

theorem rows_work (p : Input) (W : ℕ) (offset : Tape) {n : ℕ}
    (F : CNF (WeightedCNF.Input (width p) ⊕ Fin n)) (tail : Tape)
    (small : ∀C∈F,C.length≤3) :
    (rows p W offset F tail).work ≤ F.length*(3*addressBudget p W+15)+1 := by
  induction F with
  | nil => simp [rows]
  | cons C F ih =>
    have b := ih (fun D hD => small D (by simp [hD]))
    have a := clause_work p W offset C (rows p W offset F tail).tape
    have c := small C (by simp)
    change _+_+2 ≤ _
    rw [List.length_cons,Nat.add_mul]
    nlinarith

def go (p : Input) (W : ℕ) : {n : ℕ} → Program (BoolGate (WeightedCNF.Input (width p))) n → Tape → Tape → Run
  | _,.empty,_,tail => ⟨tail,1⟩
  | _,.push c g,offset,tail =>
    let a := rows p W offset (gateClauses g) tail
    let b := runRipple W offset (low W 1 []) false []
    let t := go p W c b.tape a.tape
    ⟨t.tape,t.work+a.work+b.reads+b.writes+b.gates+W+3⟩

theorem go_tape (p : Input) (W : ℕ) {n : ℕ}
    (c : Program (BoolGate (WeightedCNF.Input (width p))) n) (offset tail : Tape) :
    (go p W c offset tail).tape =
      (GateStream.go ((address (inputCount p)).via (SerializedWeights.inputs (width p)))
        W (@gateClauses _) c offset tail).tape := by
  induction c generalizing offset tail with
  | empty => rfl
  | push c g ih =>
    rw [go,ih,rows_tape,ripple_trace]
    rfl

def gateBudget (p : Input) (W : ℕ) : ℕ := 9*addressBudget p W+9*W+49

theorem go_work (p : Input) (W : ℕ) {n : ℕ}
    (c : Program (BoolGate (WeightedCNF.Input (width p))) n) (offset tail : Tape) :
    (go p W c offset tail).work ≤ n*gateBudget p W+1 := by
  induction c generalizing offset tail with
  | empty => simp [go]
  | @push n c g ih =>
    have a := rows_work p W offset (gateClauses g) tail (gate_clause_width g)
    have b := gate_clause_count g
    have t := ih (runRipple W offset (low W 1 []) false []).tape (rows p W offset (gateClauses g) tail).tape
    change _+_+(runRipple W offset (low W 1 []) false []).reads+
      (runRipple W offset (low W 1 []) false []).writes+
      (runRipple W offset (low W 1 []) false []).gates+W+3 ≤ _
    rw [ripple_trace,Nat.add_mul]
    rw [ripple_trace] at t
    dsimp only at t ⊢
    unfold gateBudget at t ⊢
    nlinarith

def produce (p : Input) {n : ℕ} (c : Program (BoolGate (WeightedCNF.Input (width p))) n) (o : Fin n) : Run :=
  let W := addressWidth n
  let a := rows p W (low W 0 []) [[(.inr o,true)]] [false]
  let b := go p W c (low W 0 []) a.tape
  let h := headerRun n b.tape
  let k := headerRun (inputCount p) h.tape
  ⟨k.tape,a.work+b.work+h.work+k.work+W+2⟩

theorem produced (p : Input) {n : ℕ} (c : Program (BoolGate (WeightedCNF.Input (width p))) n) (o : Fin n) :
    (produce p c o).tape = IndexedCNF.produce (SerializedWeights.inputs (width p)) (@gateClauses _) c o := by
  rw [produce,header_tape,header_tape,go_tape,rows_tape]
  unfold IndexedCNF.produce IndexedCNF.raw
  congr 2
  congr 1
  simp only [GateStream.chunks,GateStream.prependClause,GateStream.emitAddress,ripple_low,
    digit,Bool.false_eq_true,if_false,Nat.zero_add,Nat.add_zero,Codec.either,address]
  rfl

theorem produce_work (p : Input) {n : ℕ} (c : Program (BoolGate (WeightedCNF.Input (width p))) n) (o : Fin n) :
    (produce p c o).work ≤
      n*gateBudget p (addressWidth n)+3*addressBudget p (addressWidth n)+
      30*(n+2)^2+30*(inputCount p+2)^2+addressWidth n+19 := by
  let W := addressWidth n
  let a := rows p W (low W 0 []) [[(.inr o,true)]] [false]
  let b := go p W c (low W 0 []) a.tape
  have ra := rows_work p W (low W 0 []) [[(.inr o,true)]] [false] (by simp)
  have rb := go_work p W c (low W 0 []) a.tape
  have rh := header_work n b.tape
  have rk := header_work (inputCount p) (headerRun n b.tape).tape
  change a.work+b.work+_+_+W+2 ≤ _
  change a.work ≤ 1*(3*addressBudget p W+15)+1 at ra
  change b.work ≤ _ at rb
  dsimp only [a,b,W] at *
  omega

end Paper7.WeightedRaw.Writer
#print axioms Paper7.WeightedRaw.Writer.produced
#print axioms Paper7.WeightedRaw.Writer.produce_work
