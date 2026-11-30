import Paper7.CircuitEncodingPrune

/-! Recover the used primary-input names from the actual pruned table.
The dense address of a used name is found by scanning the dictionary,
which has at most two names per remaining gate plus the output name. -/

namespace Paper7.CircuitEncoding
open SharedCircuit
variable {I : Type} {n : ℕ}

def gateNames (g : Op I n) : List I := g.parents.filterMap Sum.getLeft?

theorem gateNames_bound (g : Op I n) : (gateNames g).length≤2 :=
  (List.length_filterMap_le _ _).trans g.fanin

theorem names_gate (g : Op I n) (i : I) : i∈gateNames g ↔ Sum.inl i∈g.parents := by
  constructor
  · intro h
    obtain ⟨v,mem,eq⟩ := List.mem_filterMap.mp h
    cases v with
    | inl a => cases eq; exact mem
    | inr j => contradiction
  · intro h; exact List.mem_filterMap.mpr ⟨.inl i,h,rfl⟩

def allNames : {n : ℕ} → Program (Op I) n → List I
  | _,.empty => []
  | _,.push p g => allNames p++gateNames g

theorem names_bound (p : Program (Op I) n) : (allNames p).length≤2*n := by
  induction p with
  | empty => rfl
  | push p g ih => simp only [allNames,List.length_append]; have := gateNames_bound g; omega

def outputNames : Wire I n → List I
  | .inl i => [i]
  | .inr _ => []

variable [DecidableEq I]

def dictionary (c : Circuit I) := (allNames c.table++outputNames c.output).dedup

theorem dict_size (c : Circuit I) : (dictionary c).length≤2*c.gates+1 := by
  have d := (List.dedup_sublist (allNames c.table++outputNames c.output)).length_le
  rw [List.length_append] at d
  have o : (outputNames c.output).length≤1 := by cases c.output <;> simp [outputNames]
  exact d.trans (by have := names_bound c.table; omega)

def address (D : List I) (i : I) (h : i∈D) : Fin D.length := ⟨D.idxOf i,List.idxOf_lt_length_iff.mpr h⟩

theorem decoded (D : List I) (i : I) (h : i∈D) : D.get (address D i h)=i :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h)

theorem address_get (D : List I) (unique : D.Nodup) (i : Fin D.length) :
    address D (D.get i) (D.get_mem i)=i := Fin.ext (List.idxOf_getElem unique i.val i.isLt)

def renameInput (D : List I) (a : Wire I n) (h : ∀i,a=.inl i → i∈D) : Wire (Fin D.length) n :=
  match a with
  | .inl i => .inl (address D i (h i rfl))
  | .inr j => .inr j

def number (D : List I) : {n : ℕ} → (p : Program (Op I) n) → (∀i∈allNames p,i∈D) →
    Program (Op (Fin D.length)) n
  | _,.empty,_ => .empty
  | _,.push p g,cover =>
    let old := number D p (fun i mem => cover i (List.mem_append_left _ mem))
    let new := g.route (fun a mem => renameInput D a (fun i eq =>
      cover i (List.mem_append_right _ ((names_gate g i).mpr (eq ▸ mem)))))
    .push old new

theorem numbered (D : List I) (p : Program (Op I) n) (cover : ∀i∈allNames p,i∈D) (x : I→Bool) :
    (number D p cover).run (Op.value (x∘D.get))=p.run (Op.value x) := by
  induction p with
  | empty => rfl
  | push p g ih =>
    funext j
    have prev := ih (fun i mem => cover i (List.mem_append_left _ mem))
    refine Fin.cases ?_ (fun j => congrFun prev j) j
    apply Op.routed
    intro a mem
    cases a with
    | inl i => exact congrArg x (decoded D i _)
    | inr j => exact congrFun prev j

def numberCircuit (c : Circuit I) : Circuit (Fin (dictionary c).length) :=
  let D := dictionary c
  let body := number D c.table (fun i mem => List.mem_dedup.mpr (List.mem_append_left _ mem))
  let out := renameInput D c.output (fun i eq => List.mem_dedup.mpr
    (List.mem_append_right _ (by rw [eq]; simp [outputNames])))
  ⟨c.gates,body,out⟩

theorem numberCircuit_exact (c : Circuit I) (x : I→Bool) :
    (numberCircuit c).eval (x∘(dictionary c).get)=c.eval x := by
  rcases c with ⟨n,p,o⟩
  cases o with
  | inl i => exact congrArg x (decoded _ i _)
  | inr j => exact congrFun (numbered _ p _ x) j

def used (c : Circuit I) := dictionary (pruned c)
def compact (c : Circuit I) := numberCircuit (pruned c)

theorem compact_exact (c : Circuit I) (x : I→Bool) :
    (used c).length≤2*c.gates+1 ∧ (compact c).gates≤c.gates ∧
      (compact c).eval (x∘(used c).get)=c.eval x := by
  obtain ⟨count,eval⟩ := pruned_exact c x
  exact ⟨(dict_size (pruned c)).trans (by omega),count,(numberCircuit_exact (pruned c) x).trans eval⟩

end Paper7.CircuitEncoding
#print axioms Paper7.CircuitEncoding.compact_exact
