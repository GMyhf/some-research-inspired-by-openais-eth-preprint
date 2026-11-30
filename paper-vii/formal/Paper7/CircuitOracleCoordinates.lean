import Paper7.CircuitOracleGateSize
import Paper7.CircuitEncodingCounts

/-! Retain every gate and every ordered oracle port, including repeated
and constant operands, while renumbering the actual primary names of
the whole DAG. No binary-declared unused coordinate is enumerated. -/

namespace Paper7.CircuitLanguages.Relativized.Gates.Coordinates
open SharedCircuit

def name : Arg w n→Option (Fin w)
  | .inr (.inl i) => some i
  | _ => none

def names : Op w n→List (Fin w)
  | .ordinary g => CircuitEncoding.gateNames g
  | .ask ps => ps.filterMap name

def allNames : {n : ℕ}→Program (Op w) n→List (Fin w)
  | _,.empty => []
  | _,.push p g => allNames p++names g

def dict (c : Circuit w) := (allNames c.table++CircuitEncoding.outputNames c.output).dedup

def arg (D : List (Fin w)) (a : Arg w n) (used : ∀i,name a=some i → i∈D) : Arg D.length n := match a with
  | .inl b => .inl b
  | .inr (.inl i) => .inr (.inl (CircuitEncoding.address D i (used i rfl)))
  | .inr (.inr j) => .inr (.inr j)

theorem line_arg (D : List (Fin w)) (a : Arg w n) (used : ∀i,name a=some i → i∈D) (x : Fin w→Bool) (r : Fin n→Bool) :
    line (x∘D.get) r (arg D a used)=line x r a := by
  rcases a with b|i|j
  · rfl
  · exact congrArg x (CircuitEncoding.decoded ..)
  · rfl

def gate (D : List (Fin w)) (g : Op w n) (used : ∀i∈names g,i∈D) : Op D.length n := match g with
  | .ordinary op => .ordinary (op.route (fun a mem => CircuitEncoding.renameInput D a (fun i eq =>
    used i ((CircuitEncoding.names_gate op i).mpr (eq ▸ mem)))))
  | .ask ps => .ask (ps.attach.map (fun a => arg D a.val (fun i yes =>
    used i (List.mem_filterMap.mpr ⟨a.val,a.property,yes⟩))))

theorem gate_value (D : List (Fin w)) (g : Op w n) (used : ∀i∈names g,i∈D) (A : Word→Bool)
    (x : Fin w→Bool) (r : Fin n→Bool) : (gate D g used).value A (x∘D.get) r=g.value A x r := by
  cases g with
  | ordinary op =>
    apply CircuitEncoding.Op.routed
    intro a mem
    cases a with
    | inl i => exact congrArg x (CircuitEncoding.decoded ..)
    | inr => rfl
  | ask ps =>
    apply congrArg A
    simp only [List.map_map]
    have f : ∀a : {a // a∈ps},line (x∘D.get) r (arg D a.val (fun i yes =>
      used i (List.mem_filterMap.mpr ⟨a.val,a.property,yes⟩)))=line x r a.val := fun a => line_arg ..
    simpa only [Function.comp_apply,List.map_subtype,List.unattach_attach] using
      (congrArg (fun t => ps.attach.map t) (funext f))

def table (D : List (Fin w)) : {n : ℕ}→(p : Program (Op w) n)→(∀i∈allNames p,i∈D)→Program (Op D.length) n
  | _,.empty,_ => .empty
  | _,.push p g,h => .push (table D p (fun i h' => h i (List.mem_append_left _ h')))
    (gate D g (fun i h' => h i (List.mem_append_right _ h')))

theorem table_value (D : List (Fin w)) (p : Program (Op w) n) (used : ∀i∈allNames p,i∈D)
    (A : Word→Bool) (x : Fin w→Bool) :
    (table D p used).run (Op.value A (x∘D.get))=p.run (Op.value A x) := by
  induction p with
  | empty => rfl
  | push p g ih =>
    have prev := ih (fun i h => used i (List.mem_append_left _ h))
    funext j
    refine Fin.cases ?_ (fun i => congrFun prev i) j
    change (gate D g _).value A (x∘D.get) ((table D p _).run _)=_
    rw [prev,gate_value]
    rfl

def compact (c : Circuit w) : Circuit (dict c).length :=
  ⟨c.gates,table (dict c) c.table (fun i h => List.mem_dedup.mpr (List.mem_append_left _ h)),
    CircuitEncoding.renameInput (dict c) c.output (fun i eq => List.mem_dedup.mpr
      (List.mem_append_right _ (by rw [eq]; simp [CircuitEncoding.outputNames])))⟩

theorem exact (c : Circuit w) (A : Word→Bool) (x : Fin w→Bool) : (compact c).value A (x∘(dict c).get)=c.value A x := by
  obtain ⟨n,p,o⟩ := c
  cases o with
  | inl i => exact congrArg x (CircuitEncoding.decoded ..)
  | inr j => exact congrFun (table_value _ _ _ _ _) j

end Paper7.CircuitLanguages.Relativized.Gates.Coordinates
#print axioms Paper7.CircuitLanguages.Relativized.Gates.Coordinates.exact
