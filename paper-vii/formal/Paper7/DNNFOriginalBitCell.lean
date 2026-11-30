import Paper7.DNNFOriginalBitPointer

/-! The five actual records for every bag/assignment pair. All gates and
both ordered child addresses are produced from the encoded nice records.
The input width, node count and row index determine the public wiring. -/
namespace Paper7.DNNF.OrdinaryFile.Writer
open WordSimulation BitStream

abbrev Fields (I : Type) (a s : ℕ) := GatePin a s → Block I Unit

def constF {I : Type} {a s : ℕ} (v : Bool) : Fields I a s
  | .flag => .constant v | _ => .constant false

def litF {I : Type} {a s : ℕ} (label : Fin a→I) (positive : Bool) : Fields I a s
  | .nonConstant => .constant true | .flag => .constant positive
  | .label j => .input (label j) | _ => .constant false

def branchF {I : Type} {a s : ℕ} (conj : Bool) (l r : ℕ→Block I Unit) : Fields I a s
  | .nonConstant | .branch => .constant true | .flag => .constant conj
  | .child false j => l j.val | .child true j => r j.val | _ => .constant false

def ifF {I : Type} {a s : ℕ} (bit : I) (x y : Fields I a s) : Fields I a s :=
  fun p => PackedLog.choose (.input bit) (x p) (y p)

def cellFields {a N w s : ℕ} (i : Fin N) (k : Fin (2^w)) (p : Part) : Fields (NicePin a N w) a s :=
  let test := fun t => ifF (.kind i t)
  let fixed := fun part j => Block.constant (addressBit i k part j)
  let follow := pointer (a := a) i k
  match p with
  | .low => test .forget (litF (.label i) false) (constF false)
  | .high => test .forget (litF (.label i) true) (constF false)
  | .left => test .forget (branchF true (fixed .low) (follow false false)) (constF false)
  | .right => test .forget (branchF true (fixed .high) (follow false true)) (constF false)
  | .result => ifF (.allowed i k)
      (test .leaf (constF true)
        (test .pass (branchF false (fixed .low) (follow false false))
          (test .forget (branchF false (fixed .left) (fixed .right))
            (branchF true (follow false false) (follow true false))))) (constF false)

def packedGate {V J : Type} {m s : ℕ} (e : V ≃ Fin m) (num : J→ℕ) (G : Gate V J) :
    GatePin (addressWidth m) s→Bool
  | .nonConstant => match G with | .const _ => false | _ => true
  | .branch => match G with | .branch .. => true | _ => false
  | .flag => match G with | .const b | .lit _ b | .branch b _ => b
  | .label j => match G with | .lit x _ => (e x).val.testBit j.val | _ => false
  | .child b j => match G with | .branch _ f => (num (f b)).testBit j.val | _ => false

theorem pack_bodyAt {V J : Type} {m g : ℕ} (e : V ≃ Fin m) (P : GateTable V J g) (z : J)
    (p : GatePin (addressWidth m) (P.code z).val) :
    gatePins e (P.bodyAt z) p = packedGate e (fun j => (P.code j).val) (P.node z) p := by
  unfold GateTable.bodyAt
  split <;> rename_i h <;> (conv_rhs => rw [h]) <;> cases p <;> rfl

theorem cellFields_value {V : Type} [DecidableEq V] {m N w s : ℕ} (e : V ≃ Fin m) (T : Nice V N)
    (hw : ∀ i,(T.bag i).card≤w) (i : Fin N) (k : Fin (2^w)) (p : Part) (port : GatePin (addressWidth m) s) :
    (cellFields i k p port).run (nicePins e T hw) () =
      packedGate e (fun j => ((addrCode N w) j).val) (T.cell hw (entry i k p)) port := by
  have edge (side b : Bool) (j : ℕ) (child : Fin i.val)
      (target : stepChild (i := i) (T.step i) side = some (down i child)) :
      (pointer i k side b j).run (nicePins e T hw) () =
        ((addrCode N w) (T.childAddr hw i k child b)).val.testBit j :=
    pointer_value e T hw i k side b j (down i child) target
  cases step : T.step i with
  | leaf =>
    cases p <;> cases port <;> try rename_i side _; cases side
    all_goals by_cases ok : T.decode hw i k∈T.rows i <;>
      simp [cellFields,ifF,constF,litF,branchF,PackedLog.choose_run,Block.run,nicePins,kindOf,step,
        Nice.cell,entry,packedGate,ok]
  | pass t =>
    have E (s b : Bool) (j : ℕ) := edge s b j t (by rw [step]; rfl)
    cases p <;> cases port <;> try rename_i side _; cases side
    all_goals by_cases ok : T.decode hw i k∈T.rows i <;>
      simp [cellFields,ifF,constF,litF,branchF,PackedLog.choose_run,Block.run,nicePins,kindOf,step,
        Nice.cell,entry,packedGate,ok,pair,addressBit,E]
  | forget x t =>
    have E (s b : Bool) (j : ℕ) := edge s b j t (by rw [step]; rfl)
    cases p <;> cases port <;> try rename_i side _; cases side
    all_goals by_cases ok : T.decode hw i k∈T.rows i <;>
      simp [cellFields,ifF,constF,litF,branchF,PackedLog.choose_run,Block.run,nicePins,kindOf,step,
        Nice.cell,entry,packedGate,ok,pair,addressBit,E]
  | join t u =>
    have E (s b : Bool) (j : ℕ) := edge s b j (pair t u s) (by rw [step]; rfl)
    cases p <;> cases port <;> try rename_i side _; cases side
    all_goals by_cases ok : T.decode hw i k∈T.rows i <;>
      simp [cellFields,ifF,constF,litF,branchF,PackedLog.choose_run,Block.run,nicePins,kindOf,step,
        Nice.cell,entry,packedGate,ok,pair,addressBit,E]

theorem constF_cost {I : Type} {a s} (b : Bool) (p) : (constF (I := I) (a := a) (s := s) b p).gates = 1 := by
  cases p <;> rfl

theorem litF_cost {I : Type} {a s} (l : Fin a→I) (b : Bool) (p : GatePin a s) : (litF l b p).gates ≤ 1 := by
  cases p <;> simp [litF,Block.gates]

theorem branchF_cost {I : Type} {a s} (b : Bool) (l r : ℕ→Block I Unit) (p : GatePin a s)
    (P : ℕ) (lmax : ∀ j,(l j).gates≤P) (rmax : ∀ j,(r j).gates≤P) :
    (branchF b l r p).gates ≤ P+1 := by
  cases p with
  | child side j => cases side <;> first | exact (lmax _).trans (Nat.le_succ _) | exact (rmax _).trans (Nat.le_succ _)
  | _ => simp [branchF,Block.gates]

def fieldPrice (a N w : ℕ) := 5*(pointerPrice a N w+2)+12

theorem cellFields_cost {a N w s : ℕ} (i : Fin N) (k : Fin (2^w)) (p : Part) (q : GatePin a s) :
    (cellFields i k p q).gates ≤ fieldPrice a N w := by
  let P := pointerPrice a N w+1
  have fixed (part : Part) (j : ℕ) : (Block.constant (I := NicePin a N w) (addressBit i k part j)).gates≤P := Nat.le_add_left _ _
  have follow (side b : Bool) (j : ℕ) : (pointer (a := a) i k side b j).gates ≤ P :=
    (pointer_cost _ _ _ _ _).trans (Nat.le_succ _)
  have bounded (op : Bool) (l r : ℕ→Block (NicePin a N w) Unit) (hl : ∀ j,(l j).gates≤P)
      (hr : ∀ j,(r j).gates≤P) := branchF_cost op l r q P hl hr
  have left := bounded true (fun j => .constant (addressBit i k .low j)) (pointer i k false false) (fixed _) (follow _ _)
  have right := bounded true (fun j => .constant (addressBit i k .high j)) (pointer i k false true) (fixed _) (follow _ _)
  have pass := bounded false (fun j => .constant (addressBit i k .low j)) (pointer i k false false) (fixed _) (follow _ _)
  have forget := bounded false (fun j => .constant (addressBit i k .left j)) (fun j => .constant (addressBit i k .right j)) (fixed _) (fixed _)
  have join := bounded true (pointer i k false false) (pointer i k true false) (follow _ _) (follow _ _)
  have lo := litF_cost (NicePin.label (a := a) (w := w) i) false q
  have hi := litF_cost (NicePin.label (a := a) (w := w) i) true q
  simp only [P] at left right pass forget join
  cases p <;> simp only [cellFields,ifF,PackedLog.choose_cost,Block.gates_input,zero_add,constF_cost,fieldPrice] <;> omega

end Paper7.DNNF.OrdinaryFile.Writer
#print axioms Paper7.DNNF.OrdinaryFile.Writer.cellFields_value
#print axioms Paper7.DNNF.OrdinaryFile.Writer.cellFields_cost
