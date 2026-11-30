import Paper7.WilliamsIKWHardSource

/-! Fan-in-two tabulation, free primary rewiring, and simultaneous
substitution into every input of a previously listed C1 obstruction. -/
noncomputable section
namespace Paper7.WilliamsIKW.Boards
open scoped BigOperators
open CircuitEncoding CircuitWilliams SharedCircuit WilliamsHierarchy WilliamsCertificate BooleanExpressions
theorem counted (p:Program (TruthCNF.Gate I) n):noninputs p≤n:=by
  induction p with
  | empty=>rfl
  | push p g ih=>cases g <;>simp only [noninputs] <;>omega
theorem expression_fee (w:ℕ) (f:(Fin w→Bool)→Bool):(truthExpr w f).charge+10≤11*2^w:=by
  induction w with
  | zero=>rfl
  | succ w ih=>
    simp only [truthExpr,Expr.charge,Expr.charge_map,pow_succ]
    have a:=ih (fun x=>f (Fin.cons false x));have b:=ih (fun x=>f (Fin.cons true x))
    omega
theorem table_fee (w:ℕ) (f:(Fin w→Bool)→Bool):(tableCircuit w f).gates≤11*2^w:=by
  let t:=TruthComposition.ofExpr (truthExpr w f)
  have count:(tableCircuit w f).gates=noninputs t.body:=(fromTruth_exact t (fun _=>false)).1
  rw [count];apply (counted t.body).trans
  have length_:t.length=(truthExpr w f).charge:=TruthComposition.ofExpr_length _
  rw [length_];have fee:=expression_fee w f;omega
def rewire (h:J→I) (C:Circuit J):Circuit I:=(⟨0,.empty,fun j=>.inl (h j)⟩:Board I J).compose C
theorem rewired (h:J→I) (C:Circuit J):(rewire h C).gates=C.gates ∧
    ∀z:I→Bool,(rewire h C).eval z=C.eval (z∘h):=by
  refine ⟨zero_add _,?_⟩;intro z;exact Board.composed .. 
def prepend (b:Board I (Fin n)) (C:Circuit I):Board I (Fin (n+1)):=
  ⟨b.gates+C.gates,plug b.table Sum.inl C.table,
       Fin.cases (plugWire Sum.inl C.gates C.output) (fun j=>keep C.gates (b.outputs j))⟩
theorem prepended (b:Board I (Fin n)) (C:Circuit I) (x:I→Bool):
    (prepend b C).read x=Fin.cons (C.eval x) (b.read x):=by
  funext i;refine Fin.cases ?_ (fun j=>?_) i
  · exact (plug_eval b.table Sum.inl C.table x).2 C.output
  · exact (plug_eval b.table Sum.inl C.table x).1 (b.outputs j)
def vector (I:Type):(n:ℕ)→(Fin n→Circuit I)→Board I (Fin n)
  | 0,_=>⟨0,.empty,Fin.elim0⟩
  | n+1,t=>prepend (vector I n (t∘Fin.succ)) (t 0)
theorem vector_exact (n:ℕ) (t:Fin n→Circuit I):(vector I n t).gates=∑i:Fin n,(t i).gates ∧
    ∀x:I→Bool,(vector I n t).read x=fun i=>(t i).eval x:=by
  induction n with
  | zero=>exact ⟨by simp [vector],fun _=>funext (fun i=>i.elim0)⟩
  | succ n ih=>
    obtain ⟨size,val⟩:=ih (t∘Fin.succ);rw [vector]
    constructor
    · change _+(t 0).gates=_;rw [size,Fin.sum_univ_succ];exact Nat.add_comm .. 
    · intro x;rw [prepended,val];funext i;exact Fin.cases rfl (fun _=>rfl) i
end Paper7.WilliamsIKW.Boards
#print axioms Paper7.WilliamsIKW.Boards.table_fee
#print axioms Paper7.WilliamsIKW.Boards.vector_exact
