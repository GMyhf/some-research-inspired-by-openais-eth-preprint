import Paper7.CircuitRaceFilePrimitives

/-! A finite zipper records both tracks of one ordinary tape. Its head
cell is always present. Moving into the unrecorded part inserts a blank
cell, and the entire finite record has an ordinary polynomial printer. -/
noncomputable section
namespace Paper7.CircuitRace
open NativeDfsControl.Files NativeDfsLeaf.MaskFile WordSimulation.MultiTape

structure Tape where
  left:List Cell
  now:Cell
  right:List Cell

def Tape.file (z:Tape):Word := pair (cells z.left) (cell z.now++cells z.right)
def Tape.put (z:Tape) (a:Cell):Tape := ⟨z.left,a,z.right⟩
def Tape.leftward (z:Tape):Tape := ⟨z.left.tail,z.left.headD blank,z.now::z.right⟩
def Tape.rightward (z:Tape):Tape := ⟨z.now::z.left,z.right.headD blank,z.right.tail⟩
def Tape.move (z:Tape) (d:Fin 3):Tape := if d=0 then z.leftward else if d=1 then z else z.rightward
def Tape.update (z:Tape) (a:Cell) (d:Fin 3):Tape := (z.put a).move d

def Tape.at (z:Tape):ℤ→Cell
  | .ofNat 0=>z.now
  | .ofNat (n+1)=>z.right.getD n blank
  | .negSucc n=>z.left.getD n blank

theorem get_zero (xs:List Cell):xs.getD 0 blank=xs.headD blank:=by cases xs <;>rfl
theorem get_tail (xs:List Cell) (n:ℕ):xs.tail.getD n blank=xs.getD (n+1) blank:=by
  cases xs <;>simp

theorem Tape.at_put (z:Tape) (a:Cell) (p:ℤ):(z.put a).at p=if p=0 then a else z.at p:=by
  cases p with
  | ofNat n=>
    cases n with
    | zero=>rfl
    | succ n=>
      rw [if_neg (by change ((n+1:ℕ):ℤ)≠0;exact_mod_cast (Nat.succ_ne_zero n) : Int.ofNat (n+1)≠0)]
      rfl
  | negSucc n=>simp [Tape.at,Tape.put]

theorem Tape.at_left (z:Tape) (p:ℤ):z.leftward.at p=z.at (p-1):=by
  cases p with
  | ofNat n=>
    cases n with
    | zero=>exact (get_zero z.left).symm
    | succ n=>
      cases n with
      | zero=>rfl
      | succ n=>
        rw [show Int.ofNat (n+1+1)-1=Int.ofNat (n+1) by change ((n+1+1:ℕ):ℤ)-1=((n+1:ℕ):ℤ);push_cast;ring]
        exact List.getD_cons_succ
  | negSucc n=>
    change z.left.tail.getD n blank=z.left.getD (n+1) blank
    exact get_tail ..

theorem Tape.at_right (z:Tape) (p:ℤ):z.rightward.at p=z.at (p+1):=by
  cases p with
  | ofNat n=>
    cases n with
    | zero=>exact (get_zero z.right).symm
    | succ n=>
      change z.right.tail.getD n blank=z.right.getD (n+1) blank
      exact get_tail ..
  | negSucc n=>
    cases n with
    | zero=>rfl
    | succ n=>
      change (z.now::z.left).getD (n+1) blank=z.left.getD n blank
      exact List.getD_cons_succ

theorem Tape.at_move (z:Tape) (d:Fin 3) (p:ℤ):
    (z.move d).at p=z.at (p+displacement d):=by
  fin_cases d
  · simpa [Tape.move,displacement,sub_eq_add_neg] using z.at_left p
  · simp [Tape.move,displacement]
  · simpa [Tape.move,displacement] using z.at_right p

theorem Tape.at_update (z:Tape) (a:Cell) (d:Fin 3) (p:ℤ):
    (z.update a d).at p=if p+displacement d=0 then a else z.at (p+displacement d):=by
  rw [Tape.update,Tape.at_move,Tape.at_put]

theorem Tape.left_file:Prints Tape.file (fun z=>cells z.left):=(copy Tape.file).first
theorem Tape.tail_file:Prints Tape.file (fun z=>cells z.right):=
  (copy Tape.file).second.then_ ((dropOne _ _).then_ (dropOne _ _))
theorem Tape.now_file:Prints Tape.file (fun z=>cell z.now):=by
  have first:Prints Tape.file (fun z=>[z.now.1]):=(copy Tape.file).second.then_ (takeBit _ _)
  have second:Prints Tape.file (fun z=>[z.now.2]):=
    (copy Tape.file).second.then_ ((dropOne _ _).then_ (takeBit _ _))
  exact first.append second

theorem Tape.put_file (a:Cell):Prints Tape.file (fun z=>(z.put a).file):=
  Tape.left_file.both ((constant Tape.file (cell a)).append Tape.tail_file)

theorem Tape.leftward_file:Prints Tape.file (fun z=>z.leftward.file):=by
  have left:=Tape.left_file.then_ (cell_tail.reindex Tape.left)
  have head:=Tape.left_file.then_ (cell_head.reindex Tape.left)
  have rest:=Tape.now_file.append Tape.tail_file
  exact left.both (head.append rest)

theorem Tape.rightward_file:Prints Tape.file (fun z=>z.rightward.file):=by
  have left:=Tape.now_file.append Tape.left_file
  have head:=Tape.tail_file.then_ (cell_head.reindex Tape.right)
  have rest:=Tape.tail_file.then_ (cell_tail.reindex Tape.right)
  exact left.both (head.append rest)

theorem Tape.move_file (d:Fin 3):Prints Tape.file (fun z=>(z.move d).file):=by
  fin_cases d
  · exact Tape.leftward_file
  · exact copy Tape.file
  · exact Tape.rightward_file

theorem Tape.update_file (a:Cell) (d:Fin 3):Prints Tape.file (fun z=>(z.update a d).file):=
  (Tape.put_file a).then_ ((Tape.move_file d).reindex (fun z:Tape=>z.put a))

end Paper7.CircuitRace
#print axioms Paper7.CircuitRace.Tape.at_update
#print axioms Paper7.CircuitRace.Tape.update_file
