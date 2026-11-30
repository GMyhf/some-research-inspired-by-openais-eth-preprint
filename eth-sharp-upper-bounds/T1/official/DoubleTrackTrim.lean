import Lean
namespace SharpETH.PortTrim

/-- Contiguous data with at most one exterior blank under the head. -/
structure Tape where
  left : List Bool
  head : Option Bool
  right : List Bool
  deriving DecidableEq

def place (l r : List Bool) : Tape := ⟨l, r.head?, r.tail⟩
def moveR (T : Tape) : Tape :=
  match T.head with
  | none => place T.left []
  | some b => place (b :: T.left) T.right
def moveL (T : Tape) : Tape :=
  match T.left with
  | [] => ⟨[], none, T.head.toList ++ T.right⟩
  | b :: bs => ⟨bs, some b, T.head.toList ++ T.right⟩

inductive PC where
  | scan | trim | eraseMove | rewind | zeroWrite | answer (nonzero : Bool)
  | finish (nonzero : Bool) | halt (nonzero : Bool)
  deriving DecidableEq

structure Cfg where
  pc : PC
  count : Tape
  answer : Option Bool := none
  deriving DecidableEq

/-- A genuine interpreted microstep in the portable tape model. Each
nonhalting case does a single move, a single symbol write, or a halt. -/
def step (c : Cfg) : Option Cfg :=
  match c.pc with
  | .scan => some (if c.count.head.isSome then
      {c with count := moveR c.count}
    else {c with pc := .trim, count := moveL c.count})
  | .trim =>
    match c.count.head with
    | some false => some {c with pc := .eraseMove, count := {c.count with head := none}}
    | some true => some {c with pc := .rewind, count := moveL c.count}
    | none => some {c with pc := .zeroWrite, count := place [] c.count.right}
  | .eraseMove => some {c with pc := .trim, count := moveL c.count}
  | .rewind => some (if c.count.head.isSome then
      {c with count := moveL c.count}
    else {c with pc := .answer true, count := place [] c.count.right})
  | .zeroWrite => some {c with pc := .answer false, count := {c.count with head := some false}}
  | .answer b => some {c with pc := .finish b, answer := some b}
  | .finish b => some {c with pc := .halt b}
  | .halt _ => none

inductive Run : Nat → Cfg → Cfg → Prop where
  | zero (c) : Run 0 c c
  | next {n c c' c''} (s : step c = some c') (later : Run n c' c'') :
    Run (n+1) c c''

theorem Run.append (R : Run n c d) (S : Run m d e) : Run (n+m) c e := by
  induction R with
  | zero => simpa using S
  | @next n c c' c'' h _ ih =>
      simpa [Nat.succ_add] using Run.next h (ih S)

theorem scan (xs l : List Bool) :
    Run xs.length ⟨.scan, place l xs, none⟩
      ⟨.scan, place (xs.reverse ++ l) [], none⟩ := by
  induction xs generalizing l with
  | nil => exact Run.zero _
  | cons b bs ih =>
      simpa [List.reverse_cons, List.append_assoc] using
        Run.next (n := bs.length) (c := ⟨.scan, place l (b :: bs), none⟩)
          (show step _ = some ⟨.scan, place (b :: l) bs, none⟩ by rfl) (ih (b :: l))

theorem erase_zeroes (k : Nat) (rev : List Bool) :
    Run (2*k) ⟨.trim, moveL (place (List.replicate k false ++ rev) []), none⟩
      ⟨.trim, moveL (place rev []), none⟩ := by
  induction k with
  | zero => exact Run.zero _
  | succ k ih =>
      have h : Run (2*k+1)
          ⟨.eraseMove, place (List.replicate k false ++ rev) [], none⟩
          ⟨.trim, moveL (place rev []), none⟩ :=
        Run.next (by rfl) ih
      simpa [List.replicate_succ, Nat.mul_succ] using
        Run.next (c := ⟨.trim, moveL (place (List.replicate (k+1) false ++ rev) []), none⟩)
          (show step _ = some ⟨.eraseMove, place (List.replicate k false ++ rev) [], none⟩ by rfl) h

theorem rewind (l r : List Bool) :
    Run l.length ⟨.rewind, moveL (place l r), none⟩
      ⟨.rewind, moveL (place [] (l.reverse ++ r)), none⟩ := by
  induction l generalizing r with
  | nil => exact Run.zero _
  | cons b bs ih =>
      have h := ih (b :: r)
      simpa [List.reverse_cons, List.append_assoc] using
        Run.next (c := ⟨.rewind, moveL (place (b::bs) r), none⟩)
          (show step _ = some ⟨.rewind, moveL (place bs (b::r)), none⟩ by
            simp [step, moveL, place]; cases r <;> rfl) h

theorem actual_nonzero (bits rev : List Bool) (k : Nat)
    (shape : bits.reverse = List.replicate k false ++ true :: rev) :
    Run (2*bits.length+k+4) ⟨.scan, place [] bits, none⟩
      ⟨.halt true, place [] (rev.reverse ++ [true]), some true⟩ := by
  have hlen := congrArg List.length shape
  simp at hlen
  have s := scan bits []
  simp only [List.append_nil, shape] at s
  have e := erase_zeroes k (true::rev)
  have s' := s.append (Run.next (by rfl) e)
  have r := rewind rev [true]
  have back (xs : List Bool) : moveL (place [] xs) = ⟨[],none,xs⟩ := by cases xs <;> rfl
  have tail : Run 3 ⟨.rewind, moveL (place [] (rev.reverse ++ [true])), none⟩
      ⟨.halt true, place [] (rev.reverse ++ [true]), some true⟩ := by
    rw [back]
    exact Run.next (by rfl) (Run.next (by rfl) (Run.next (by rfl) (Run.zero _)))
  have resume : Run ((rev.length+3)+1) ⟨.trim, moveL (place (true::rev) []), none⟩
      ⟨.halt true, place [] (rev.reverse ++ [true]), some true⟩ :=
    Run.next (by rfl) (r.append tail)
  have h := s'.append resume
  have ht : bits.length + (2*k+1) + (rev.length+3+1) = 2*bits.length+k+4 := by omega
  exact ht ▸ h

theorem actual_zero (bits : List Bool)
    (shape : bits.reverse = List.replicate bits.length false) :
    Run (3*bits.length+5) ⟨.scan, place [] bits, none⟩
      ⟨.halt false, place [] [false], some false⟩ := by
  have s := scan bits []
  simp only [List.append_nil, shape] at s
  have e := erase_zeroes bits.length []
  simp only [List.append_nil] at e
  have tail : Run 4 ⟨.trim, moveL (place [] []), none⟩
      ⟨.halt false, place [] [false], some false⟩ :=
    Run.next (by rfl) (Run.next (by rfl) (Run.next (by rfl) (Run.next (by rfl) (Run.zero _))))
  have mode := s.append (Run.next (by rfl) (e.append tail))
  have ht : bits.length + (2*bits.length+4+1) = 3*bits.length+5 := by omega
  exact ht ▸ mode

#print axioms actual_nonzero
#print axioms actual_zero

/-- Result coordinates: zero or number of erased high zeroes and reversed
lower significant bits. -/
def classify : List Bool → Option (Nat × List Bool)
  | [] => none
  | true :: bs => some (0, bs)
  | false :: bs => (classify bs).map (fun (k, rev) => (k+1, rev))

theorem classify_none (bits : List Bool) (h : classify bits = none) :
    bits = List.replicate bits.length false := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · have hs : classify bs = none := by
        cases e : classify bs <;> simp [classify,e] at h ⊢
      simpa [List.replicate_succ] using congrArg (List.cons false) (ih hs)
    · simp [classify] at h

theorem classify_some (bits : List Bool) (k : Nat) (rev : List Bool)
    (h : classify bits = some (k,rev)) :
    bits = List.replicate k false ++ true :: rev := by
  induction bits generalizing k rev with
  | nil => simp [classify] at h
  | cons b bs ih =>
    cases b
    · cases e : classify bs with
      | none => simp [classify,e] at h
      | some kv =>
        obtain ⟨j,t⟩ := kv
        simp [classify,e] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [List.replicate_succ,ih j t e]
    · simp [classify] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl

def normalized (bits : List Bool) : List Bool :=
  match classify bits.reverse with
  | none => [false]
  | some (_, rev) => rev.reverse ++ [true]

def charges (bits : List Bool) : Nat :=
  match classify bits.reverse with
  | none => 3 * bits.length + 5
  | some (k, _) => 2 * bits.length + k + 4

theorem actual_all (bits : List Bool) :
    Run (charges bits) ⟨.scan, place [] bits, none⟩
      ⟨.halt (classify bits.reverse).isSome, place [] (normalized bits),
        some (classify bits.reverse).isSome⟩ := by
  cases e : classify bits.reverse with
  | none =>
    simpa [normalized,charges,e] using actual_zero bits (by simpa using classify_none _ e)
  | some kv =>
    obtain ⟨k,rev⟩ := kv
    simpa [normalized,charges,e] using actual_nonzero bits rev k (classify_some _ _ _ e)

theorem actual_empty :
    Run 5 ⟨.scan,place [] [],none⟩ ⟨.halt false,place [] [false],some false⟩ :=
  actual_all []

#print axioms classify_none
#print axioms classify_some
#print axioms actual_all
#print axioms actual_empty

/-- The visited head coordinate of the serial protocol on well-formed
configurations: a blank in trim/rewind is the left sentinel, whereas the
blank in scan or eraseMove is on the right. -/
def position (c : Cfg) : Int :=
  match c.pc, c.count.head with
  | .trim, none | .rewind, none => -1
  | _, _ => c.count.left.length

def volume (T : Tape) : Nat := T.left.length + T.head.toList.length + T.right.length

def bounded (W : Nat) (c : Cfg) : Prop :=
  c.count.left.length ≤ W ∧ (c.pc = .scan → volume c.count ≤ W)

private theorem place_volume (l r : List Bool) :
    volume (place l r) = l.length + r.length := by
  cases r <;> simp [volume,place] <;> omega

private theorem moveL_left_le (T : Tape) :
    (moveL T).left.length ≤ T.left.length := by
  cases T with
  | mk l h r => cases l <;> simp [moveL]

theorem bound_step {W : Nat} {c d : Cfg} (h : step c = some d) (b : bounded W c) :
    bounded W d := by
  obtain ⟨p,⟨l,hd,r⟩,ans⟩ := c
  cases p <;> cases hd <;> try contradiction
  all_goals try (rename_i flag; cases flag)
  all_goals simp [step] at h
  all_goals subst d
  all_goals simp [bounded, volume, place] at b ⊢
  all_goals try cases l <;> simp [moveL] at *
  all_goals try cases r <;> simp [place,moveR] at *
  all_goals omega
theorem bound_run (R : Run n c d) (b : bounded W c) : bounded W d := by
  induction R with
  | zero => exact b
  | next h _ ih => exact ih (bound_step h b)

theorem position_bound {W : Nat} {c : Cfg} (b : bounded W c) :
    -(1:Int) ≤ position c ∧ position c ≤ (W:Int) := by
  obtain ⟨p,⟨l,h,r⟩,ans⟩ := c
  have hl : l.length ≤ W := b.1
  cases p <;> cases h <;> simp [position] <;> omega

theorem all_prefix_head (bits : List Bool) (path : Run n ⟨.scan,place [] bits,none⟩ c) :
    -(1:Int) ≤ position c ∧ position c ≤ (bits.length : Int) := by
  apply position_bound
  apply bound_run path
  exact ⟨Nat.zero_le _, fun _ => by rw [place_volume]; simp⟩

#print axioms all_prefix_head

end SharpETH.PortTrim







