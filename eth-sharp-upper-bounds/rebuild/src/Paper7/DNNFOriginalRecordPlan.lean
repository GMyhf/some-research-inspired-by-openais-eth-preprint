import Paper7.DNNFOriginalRecordPorts

/-! A public postorder plan carries one finite bit circuit at each output
record. Constructing those circuits by source recursion avoids a search
over possible tree layouts or possible assignments. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder
open OrdinaryFile.Writer BitStream WordSimulation
variable {V I : Type} [DecidableEq V] {m a w : ℕ}

inductive RecordPlan (I : Type) (a w : ℕ) where
  | leaf (row : Block I (RecordPin a w))
  | one (q : RecordPlan I a w) (row : Block I (RecordPin a w))
  | two (l r : RecordPlan I a w) (row : Block I (RecordPin a w))

def RecordPlan.layout : RecordPlan I a w→Layout
  | .leaf _ => .leaf | .one q _ => .one q.layout | .two p q _ => .two p.layout q.layout

def RecordPlan.atIndex : RecordPlan I a w→ℕ→Block I (RecordPin a w)
  | .leaf row,_ => row
  | .one q row,n => if n<q.layout.count then q.atIndex n else row
  | .two p q row,n => if n<p.layout.count then p.atIndex n
      else if n<p.layout.count+q.layout.count then q.atIndex (n-p.layout.count) else row

def RecordPlan.maxCost : RecordPlan I a w→ℕ
  | .leaf row => row.gates
  | .one q row => max q.maxCost row.gates
  | .two p q row => max (max p.maxCost q.maxCost) row.gates

theorem RecordPlan.index_cost (u : RecordPlan I a w) (n : ℕ) : (u.atIndex n).gates≤u.maxCost := by
  induction u generalizing n with
  | leaf => exact le_rfl
  | one q row ih =>
    change _≤max _ _
    rw [atIndex]
    split
    · exact (ih _).trans (le_max_left ..)
    · exact le_max_right .. 
  | two p q row hp hq =>
    change _≤max (max _ _) _
    rw [atIndex]
    split
    · exact (hp _).trans ((le_max_left ..).trans (le_max_left ..))
    · split
      · exact (hq _).trans ((le_max_right ..).trans (le_max_left ..))
      · exact le_max_right ..

def RecordPlan.records (u : RecordPlan I a w) := Bitonic.bank u.layout.count (fun i => u.atIndex i.val)

theorem RecordPlan.cost (u : RecordPlan I a w) : u.records.gates≤u.layout.count*u.maxCost := by
  rw [records,Bitonic.bank_gates]
  calc
    _ ≤ ∑ _i : Fin u.layout.count,u.maxCost := Finset.sum_le_sum (fun i _ => u.index_cost i.val)
    _ = _ := by simp

structure Represents (e : V ≃ Fin m) (v : I→Bool) (u : RecordPlan I (addressWidth m) w) (t : Binary V) : Prop where
  layout : u.layout = skeleton t
  row (n : ℕ) : (u.atIndex n).run v = recordPins e w (t.sub (Binary.lookup t n).1)

theorem represents_leaf (e : V ≃ Fin m) (v : I→Bool) (b : Bag V) (row : Block I (RecordPin (addressWidth m) w))
    (h : row.run v = recordPins e w (.leaf b)) : Represents e v (.leaf row) (.leaf b) :=
  ⟨rfl,fun _ => h⟩

theorem Represents.pass {e : V ≃ Fin m} {v : I→Bool} {t : Binary V} {u : RecordPlan I (addressWidth m) w}
    (ok : Represents e v u t) (target : Finset V) (row : Block I (RecordPin (addressWidth m) w))
    (value : row.run v = recordPins e w (.pass target t)) :
    Represents e v (.one u row) (.pass target t) := by
  refine ⟨congrArg Layout.one ok.layout,?_⟩
  intro n
  by_cases low : n<t.size <;>
    simp [RecordPlan.atIndex,ok.layout,skeleton_count,low,Binary.lookup,Binary.measure_spec,Binary.sub,ok.row,value]

theorem Represents.forget {e : V ≃ Fin m} {v : I→Bool} {t : Binary V} {u : RecordPlan I (addressWidth m) w}
    (ok : Represents e v u t) (x : V) (row : Block I (RecordPin (addressWidth m) w))
    (value : row.run v = recordPins e w (.forget x t)) :
    Represents e v (.one u row) (.forget x t) := by
  refine ⟨congrArg Layout.one ok.layout,?_⟩
  intro n
  by_cases low : n<t.size <;>
    simp [RecordPlan.atIndex,ok.layout,skeleton_count,low,Binary.lookup,Binary.measure_spec,Binary.sub,ok.row,value]

theorem Represents.join {e : V ≃ Fin m} {v : I→Bool} {p q : Binary V} {x y : RecordPlan I (addressWidth m) w}
    (hp : Represents e v x p) (hq : Represents e v y q) (target : Finset V) (row : Block I (RecordPin (addressWidth m) w))
    (value : row.run v = recordPins e w (.join target p q)) : Represents e v (.two x y row) (.join target p q) := by
  refine ⟨congrArg₂ Layout.two hp.layout hq.layout,?_⟩
  intro n
  by_cases left : n<p.size <;> by_cases mid : n<p.size+q.size <;>
    simp [RecordPlan.atIndex,hp.layout,hq.layout,skeleton_count,left,mid,Binary.lookup,Binary.measure_spec,
      Binary.sub,hp.row,hq.row,value]

def RecordPlan.compile (u : RecordPlan I a w) := assemble u.layout u.records

theorem RecordPlan.compile_cost (u : RecordPlan I a w) : u.compile.gates≤u.layout.count*u.maxCost+2 :=
  (assemble_cost _ _).le.trans (Nat.add_le_add_right u.cost _)

theorem assemble_shape (e : V ≃ Fin m) (v : I→Bool) (t : Binary V) (w : ℕ) (G : Layout)
    (shape : G=skeleton t) (cells : ℕ→Block I (RecordPin (addressWidth m) w))
    (known : ∀ n,(cells n).run v = recordPins e w (t.sub (Binary.lookup t n).1))
    (hw : ∀ i,((Binary.orderedRecords e t).bag i).card≤w) (p : NicePin (addressWidth m) G.count w) :
    (assemble G (Bitonic.bank G.count (fun i => cells i.val))).run v p = nicePins e (Binary.orderedRecords e t) hw
      (cast (congrArg (fun N => NicePin (addressWidth m) N w) ((congrArg Layout.count shape).trans (skeleton_count t))) p) := by
  subst G
  apply assemble_value
  intro i port
  rw [Bitonic.bank_run]
  exact congrFun (known i.val) port

theorem Represents.compile {e : V ≃ Fin m} {v : I→Bool} {t : Binary V} {u : RecordPlan I (addressWidth m) w}
    (ok : Represents e v u t) (hw : ∀ i,((Binary.orderedRecords e t).bag i).card≤w) (p : NicePin (addressWidth m) u.layout.count w) :
    u.compile.run v p = nicePins e (Binary.orderedRecords e t) hw
      (cast (congrArg (fun N => NicePin (addressWidth m) N w) ((congrArg Layout.count ok.layout).trans (skeleton_count t))) p) :=
  assemble_shape e v t w u.layout ok.layout u.atIndex ok.row hw p

end Paper7.DNNF.OrdinaryTree.SparseOrder
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.Represents.compile
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.RecordPlan.compile_cost
