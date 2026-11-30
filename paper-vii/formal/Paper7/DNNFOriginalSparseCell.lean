import Paper7.DNNFOriginalSparseOrder

/-! A shared comparator cell for streaming duplicate-free sorted coordinates.
The inactive representation has an all-zero word. Every input and output
payload bit is a real Boolean wire. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder
open OrdinaryFile OrdinaryFile.Writer BitStream WordSimulation

inductive Port (a : ℕ) where | present | bit (j : Fin a)
abbrev PairPort (a : ℕ) := Port a ⊕ Port a

def wordValue {V : Type} {m : ℕ} (e : V ≃ Fin m) : Option V → ℕ
  | none => 0 | some v => (e v).val

def pins {V : Type} {m : ℕ} (e : V ≃ Fin m) (x : Option V) : Port (addressWidth m)→Bool
  | .present => x.isSome | .bit j => (wordValue e x).testBit j.val

def oneWord {I : Type} (a : ℕ) (active : Block I Unit) (bits : Fin a→Block I Unit) : Block I (Port a) :=
  (Block.fork active (Block.vector a bits)).project (fun p => match p with
    | .present => .inl () | .bit j => .inr j)

def rawLess (a : ℕ) (rev : Bool) :=
  let first : Fin a→PairPort a := fun j => if rev then .inr (.bit j) else .inl (.bit j)
  let second : Fin a→PairPort a := fun j => if rev then .inl (.bit j) else .inr (.bit j)
  Extra.compare first second

def flags (a : ℕ) : Block (PairPort a ⊕ (Unit ⊕ Unit)) (Unit ⊕ Unit) :=
  let carried := Sum.inl (Sum.inl Port.present)
  let old := Sum.inl (Sum.inr Port.present)
  let lt := Sum.inr (Sum.inl ())
  let gt := Sum.inr (Sum.inr ())
  .fork (Block.combine (· && ·) (.input carried) (.binary (fun y l => !y || l) old lt))
    (Block.combine (· && ·) (.binary (· && ·) carried old) (.binary (· || ·) lt gt))

def outputPorts (a : ℕ) : Block ((PairPort a ⊕ (Unit ⊕ Unit)) ⊕ (Unit ⊕ Unit)) (PairPort a) :=
  let first (p : Port a) := Sum.inl (Sum.inl (Sum.inl p))
  let second (p : Port a) := Sum.inl (Sum.inl (Sum.inr p))
  let lower := Sum.inr (Sum.inl ())
  let active := Sum.inr (Sum.inr ())
  .fork (oneWord a (.binary (· || ·) (first .present) (second .present))
      (fun j => Block.mux lower (first (.bit j)) (second (.bit j))))
    (oneWord a (.input active) (fun j =>
      Block.combine (· && ·) (.input active) (Block.mux lower (second (.bit j)) (first (.bit j)))))

def splitBlock (a : ℕ) : Block (PairPort a) (PairPort a) :=
  (Block.fork (rawLess a false) (rawLess a true)).thread ((flags a).thread (outputPorts a))

theorem splitBlock_cost (a : ℕ) : (splitBlock a).gates ≤ 23*a+8 := by
  have l := Extra.compare_cost (I := PairPort a) (fun j : Fin a => Sum.inl (.bit j)) (fun j => .inr (.bit j))
  have r := Extra.compare_cost (I := PairPort a) (fun j : Fin a => Sum.inr (.bit j)) (fun j => .inl (.bit j))
  simp [splitBlock,rawLess,flags,outputPorts,oneWord,Block.gates]
  omega

theorem rawLess_value {V : Type} {m : ℕ} (e : V ≃ Fin m) (x y : Option V) (b : Bool) :
    (rawLess (addressWidth m) b).run (Sum.elim (pins e x) (pins e y)) () =
      if b then decide (wordValue e y < wordValue e x) else decide (wordValue e x < wordValue e y) := by
  have fit (z : Option V) : wordValue e z < 2^addressWidth m := by
    cases z with
    | none => exact Nat.two_pow_pos _
    | some z => exact (e z).isLt.trans_le (Nat.le_pow_clog (by decide : 1<2) m)
  have W (z : Option V) : bitWord (fun j => (pins e z) (.bit j)) = BitVec.ofNatLT (wordValue e z) (fit z) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    exact bitWord_digit _ ⟨j,hj⟩
  cases b
  · change (Extra.compare _ _).run _ () = _
    rw [Extra.compare_correct]
    change (bitWord (fun j => pins e x (.bit j))).ult (bitWord (fun j => pins e y (.bit j))) = _
    rw [W,W,BitVec.ult_eq_decide]
    rfl
  · change (Extra.compare _ _).run _ () = _
    rw [Extra.compare_correct]
    change (bitWord (fun j => pins e y (.bit j))).ult (bitWord (fun j => pins e x (.bit j))) = _
    rw [W,W,BitVec.ult_eq_decide]
    rfl

def cellValue {a : ℕ} (v : PairPort a→Bool) (lt gt : Bool) : PairPort a→Bool :=
  let c := v (.inl .present)
  let y := v (.inr .present)
  let best := c && (!y || lt)
  let extra := c && y && (lt || gt)
  fun
  | .inl .present => c || y
  | .inr .present => extra
  | .inl (.bit j) => if best then v (.inl (.bit j)) else v (.inr (.bit j))
  | .inr (.bit j) => extra && (if best then v (.inr (.bit j)) else v (.inl (.bit j)))

theorem splitBlock_value (a : ℕ) (v : PairPort a→Bool) :
    (splitBlock a).run v = cellValue v ((rawLess a false).run v ()) ((rawLess a true).run v ()) := by
  funext p
  rcases p with ( _ | j ) | ( _ | j ) <;>
    simp [splitBlock,flags,outputPorts,oneWord,cellValue,Block.run]

theorem splitBlock_correct {V : Type} {m : ℕ} (e : V ≃ Fin m) (x y : Option V) :
    (splitBlock (addressWidth m)).run (Sum.elim (pins e x) (pins e y)) =
      Sum.elim (pins e (splitCell e x y).1) (pins e (splitCell e x y).2) := by
  rw [splitBlock_value,rawLess_value,rawLess_value]
  funext p
  cases x with
  | none =>
    cases y <;> rcases p with ( _ | j ) | ( _ | j ) <;> simp [cellValue,pins,wordValue,splitCell]
  | some x =>
    cases y with
    | none => rcases p with ( _ | j ) | ( _ | j ) <;> simp [cellValue,pins,wordValue,splitCell]
    | some y =>
      by_cases l : e x < e y
      · have r : ¬e y < e x := lt_asymm l
        rcases p with ( _ | j ) | ( _ | j ) <;> simp [cellValue,pins,wordValue,splitCell,l,r]
      by_cases r : e y < e x
      · rcases p with ( _ | j ) | ( _ | j ) <;> simp [cellValue,pins,wordValue,splitCell,l,r]
      · obtain rfl : x=y := e.injective (le_antisymm (le_of_not_gt r) (le_of_not_gt l))
        rcases p with ( _ | j ) | ( _ | j ) <;> simp [cellValue,pins,wordValue,splitCell]

end Paper7.DNNF.OrdinaryTree.SparseOrder
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.splitBlock_correct
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.splitBlock_cost
