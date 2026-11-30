import Paper7.WordClassOpcodes

/-! An initially zero sentinel precedes the true input ports. Each bytecode
record appends its finite output vector once; all later references address
that same shared bank. -/

namespace Paper7.WordClass

open WordSimulation
open scoped BigOperators

structure State (P : ℕ) (I : Type) where
  slots : ℕ
  nonempty : 0<slots
  circuit : Native P I (Fin slots)

structure Values where
  slots : ℕ
  nonempty : 0<slots
  data : Vector Bool slots

def observe (s : State P I) (a : I→Bool) : Values :=
  ⟨s.slots,s.nonempty,Vector.ofFn (s.circuit.run a)⟩

def initial (P n : ℕ) : State P (Fin n) :=
  ⟨1+n,by omega,.seq (.fork (.constant false) (wire P n id))
    (wire P (1+n) (Fin.addCases (fun _=>Sum.inl ()) Sum.inr))⟩

def push (s : State P I) (d : OpRow) : State P I :=
  let op := tag d.opcode
  let k := arity op (min d.width P) (min d.targetWidth P)
  ⟨s.slots+k,Nat.add_pos_left s.nonempty _,.seq s.circuit
    (.seq (.fork (wire P s.slots id) (nativeRow P s.nonempty d op))
    (wire P (s.slots+k) (Fin.addCases Sum.inl Sum.inr)))⟩

def executeRow (P : ℕ) (v : Values) (d : OpRow) : Values :=
  let op := tag d.opcode
  let k := arity op (min d.width P) (min d.targetWidth P)
  let a := fun i : Fin v.slots => v.data[i]
  let out := Vector.ofFn (rowValue P v.nonempty d op a)
  ⟨v.slots+k,Nat.add_pos_left v.nonempty _,Vector.ofFn (Fin.addCases a (fun i : Fin k=>out[i]))⟩

theorem push_sound (s : State P I) (d : OpRow) (a : I→Bool) :
    observe (push s d) a=executeRow P (observe s a) d := by
  let k := arity (tag d.opcode) (min d.width P) (min d.targetWidth P)
  dsimp only [observe,push,executeRow]
  congr 1
  apply Vector.ext
  intro j hj
  let i : Fin (s.slots+k) := ⟨j,hj⟩
  have same (t : Fin (s.slots+k)) :
      ((wire P (s.slots+k) (Fin.addCases Sum.inl Sum.inr)).run
        (Sum.elim ((wire P s.slots id).run (s.circuit.run a))
          ((nativeRow P s.nonempty d (tag d.opcode)).run (s.circuit.run a)))) t=
        Fin.addCases (s.circuit.run a) (rowValue P s.nonempty d (tag d.opcode) (s.circuit.run a)) t := by
    refine Fin.addCases (fun h=>?_) (fun h=>?_) t
    · simp [wire_value]
    · simp [wire_value,row_correct]
  simpa [Native.run,wire,WireTable.get,k,Function.comp_def] using same i

def loadRows (P : ℕ) (rs : List OpRow) (s : State P I) := rs.foldl push s
def evaluateRows (P : ℕ) (rs : List OpRow) (s : Values) := rs.foldl (executeRow P) s

theorem evaluated (rs : List OpRow) (s : State P I) (a : I → Bool) :
    observe (loadRows P rs s) a=evaluateRows P rs (observe s a) := by
  induction rs generalizing s with
  | nil => rfl
  | cons d ds ih =>
    change observe (loadRows P ds (push s d)) a=evaluateRows P ds (executeRow P (observe s a) d)
    rw [ih,push_sound]

def outputs (s : State P I) (names : List ℕ) (q : ℕ) : Native P I (Fin q) :=
  .seq s.circuit (wire P q (fun i => ref s.slots (names[i.val]?.getD 0) s.nonempty))

def controller (P n q : ℕ) (data : Controller) : Native P (Fin n) (Fin q) :=
  outputs (loadRows P data.body (initial P n)) data.outputs q

def inputValues (n : ℕ) (a : Fin n → Bool) : Values :=
  ⟨1+n,by omega,Vector.ofFn (Fin.addCases (fun _=>false) a)⟩

theorem initial_values (P n : ℕ) (a : Fin n → Bool) : observe (initial P n) a=inputValues n a := by
  unfold observe initial inputValues
  congr 1
  apply Vector.ext
  intro j hj
  have eq (i : Fin (1+n)) :
      ((initial P n).circuit.run a i)=Fin.addCases (fun _ : Fin 1 => false) a i := by
    change (wire P (1+n) (Fin.addCases (fun _ : Fin 1 => Sum.inl ()) Sum.inr)).run (Sum.elim (fun _=>false) ((wire P n id).run a)) i = _
    rw [wire_value]
    refine Fin.addCases (fun t=>?_) (fun t=>?_) i
    · rw [Fin.addCases_left,Fin.addCases_left]; rfl
    · rw [Fin.addCases_right,Fin.addCases_right]; exact wire_value P n id a t
  simpa [initial] using eq ⟨j,hj⟩

def runController (P n q : ℕ) (data : Controller) (a : Fin n→Bool) : Vector Bool q :=
  let bank := evaluateRows P data.body (inputValues n a)
  Vector.ofFn fun i=>bank.data[ref bank.slots (data.outputs[i.val]?.getD 0) bank.nonempty]

theorem controller_value (P n q : ℕ) (data : Controller) (a : Fin n→Bool) (i : Fin q) :
    (controller P n q data).run a i = (runController P n q data a)[i] := by
  let final := loadRows P data.body (initial P n)
  have eq : observe final a=evaluateRows P data.body (inputValues n a) := by rw [evaluated,initial_values]
  let select (v : Values) := v.data[ref v.slots (data.outputs[i.val]?.getD 0) v.nonempty]
  calc
    _ = select (observe final a) := by simp [select,observe,final,controller,outputs,Native.run,wire,WireTable.get]
    _ = select (evaluateRows P data.body (inputValues n a)) := congrArg select eq
    _ = _ := by simp [select,runController]

theorem arity_bound (o : Opcode) (w k P : ℕ) (hw : w≤P) (hk : k≤P) : arity o w k ≤ 2*P+1 := by
  cases o <;> simp [arity] <;> omega

theorem bank_extent (P : ℕ) (ds : List OpRow) (s : State P I) :
    (loadRows P ds s).slots ≤ s.slots+ds.length*(2*P+1) := by
  induction ds generalizing s with
  | nil => simp [loadRows]
  | cons d ds ih =>
    have tail := ih (push s d)
    have b := arity_bound (tag d.opcode) (min d.width P) (min d.targetWidth P) P (min_le_right ..) (min_le_right ..)
    change (loadRows P ds (push s d)).slots≤_
    calc
      _ ≤ (push s d).slots+ds.length*(2*P+1) := tail
      _ ≤ s.slots+(2*P+1)+ds.length*(2*P+1) := Nat.add_le_add_right (Nat.add_le_add_left b _) _
      _ = _ := by rw [List.length_cons]; ring

end Paper7.WordClass
#print axioms Paper7.WordClass.controller_value
#print axioms Paper7.WordClass.bank_extent
