import Paper7.CircuitWilliamsSubstitution

/-! Williams's signed three-literal bad-clause circuit. One shared
clause reader is followed by three copies of the guessed circuit and
five Boolean gates. Its unsatisfiability tests all addressed clauses. -/
namespace Paper7.CircuitWilliams
open CircuitEncoding SharedCircuit

inductive Signal (a:ℕ) where
  | addr (j:Fin 3) (i:Fin a)
  | sign (j:Fin 3)
  | bit (j:Fin 3)

def Board.fill (b:Board I (Signal a)) (c:Circuit (Fin a)) (j:Fin 3):Board I (Signal a):=
  let addr:=fun i=>b.outputs (.addr j i);let result:=plugWire addr c.gates c.output
  ⟨b.gates+c.gates,plug b.table addr c.table,fun sig=>match sig with
    | .bit t=>if j=t then result else keep c.gates (b.outputs sig)
    | _=>keep c.gates (b.outputs sig)⟩

def setWitness (q:Signal a→Bool) (c:Circuit (Fin a)) (j:Fin 3):Signal a→Bool
  | .addr l i=>q (.addr l i)
  | .sign l=>q (.sign l)
  | .bit t=>if j=t then c.eval (fun i=>q (.addr j i)) else q (.bit t)

theorem Board.fills (b:Board I (Signal a)) (c:Circuit (Fin a)) (j:Fin 3) (x:I→Bool):
    (b.fill c j).read x=setWitness (b.read x) c j:=by
  let addr:=fun i=>b.outputs (.addr j i)
  have h:=plug_eval b.table addr c.table x
  funext z
  cases z with
  | addr l i=>exact h.1 _
  | sign l=>exact h.1 _
  | bit t=>
    by_cases y:j=t
    · subst t
      change env _ x (if j=j then _ else _)=if j=j then _ else _
      simp only [if_true];exact h.2 _
    · change env _ x (if j=t then _ else _)=if j=t then _ else _
      rw [if_neg y,if_neg y];exact h.1 _

def literalGate (j:Fin 3) : Op (Signal a) n:=.binary Bool.xor (.inl (.bit j)) (.inl (.sign j))
def lastFive (a:ℕ):Circuit (Signal a):=
  let first:=Program.push .empty (literalGate 0)
  let second:=Program.push first (literalGate 1)
  let third:=Program.push second (literalGate 2)
  let both:=Program.push third (.binary (· || ·) (.inr 2) (.inr 1))
  ⟨5,Program.push both (.binary (fun l r=>!(l||r)) (.inr 0) (.inr 1)),.inr 0⟩

def signed (b sign:Bool):Bool:=b.xor sign
def falsifies (q:Fin 3→Bool):Bool:=!((q 0 || q 1) || q 2)
theorem five (a:ℕ) (q:Signal a→Bool):
    (lastFive a).eval q=falsifies (fun j=>signed (q (.bit j)) (q (.sign j))):=rfl

def bad (b:Board I (Signal a)) (c:Circuit (Fin a)):Circuit I:=
  (((b.fill c 0).fill c 1).fill c 2).compose (lastFive a)
def satisfied (b:Board I (Signal a)) (c:Circuit (Fin a)) (z:I→Bool):Prop:=
  ∃l:Fin 3,signed (c.eval (fun i=>b.read z (.addr l i))) (b.read z (.sign l))=true

theorem size_bad (b:Board I (Signal a)) (c:Circuit (Fin a)):
    (bad b c).gates=b.gates+3*c.gates+5:=by
  change b.gates+c.gates+c.gates+c.gates+5=_;omega

theorem output (b:Board I (Signal a)) (c:Circuit (Fin a)) (z:I→Bool):
    (bad b c).eval z=falsifies (fun l=>signed (c.eval (fun i=>b.read z (.addr l i))) (b.read z (.sign l))):=by
  unfold bad;rw [Board.composed,five,Board.fills,Board.fills,Board.fills]
  congr 1
  funext l;fin_cases l <;>rfl

theorem unsat_iff (b:Board I (Signal a)) (c:Circuit (Fin a)):
    (¬∃z:I→Bool,(bad b c).eval z=true)↔∀z,satisfied b c z:=by
  have at_ (z:I→Bool):¬(bad b c).eval z=true↔satisfied b c z:=by
    let lt_ :=fun l=>signed (c.eval (fun i=>b.read z (.addr l i))) (b.read z (.sign l))
    rw [output];change (¬falsifies lt_=true)↔∃l:Fin 3,lt_ l=true
    rw [show (∃l:Fin 3,lt_ l=true) ↔ lt_ 0=true∨lt_ 1=true∨lt_ 2=true from by
      constructor
      · rintro ⟨j,h⟩;fin_cases j <;>tauto
      · rintro (h|h|h);exact ⟨0,h⟩;exact ⟨1,h⟩;exact ⟨2,h⟩]
    cases h:lt_ 0 <;>cases h':lt_ 1 <;>cases h'':lt_ 2 <;>simp [falsifies,h,h',h'']
  simpa only [not_exists] using forall_congr' at_

theorem encoded (b:Board (Fin w) (Signal a)) (c:Circuit (Fin a)):
    (Code.write (bad b c)).length=
      let g:=b.gates+3*c.gates+5
      g*(6+2*Code.width w g)+4*Code.width w g+1:=by rw [Code.size,size_bad]

end Paper7.CircuitWilliams
#print axioms Paper7.CircuitWilliams.unsat_iff
#print axioms Paper7.CircuitWilliams.encoded
