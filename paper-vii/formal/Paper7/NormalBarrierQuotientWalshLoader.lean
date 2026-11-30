import Paper7.NormalBarrierQuotientWalshTransform
import Paper7.NormalBarrierQuotientSlicePacket

/-! Ordinary finite control for expanding a single standard binary
slice packet to the two marked arithmetic tapes and the unary counter. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming
open CircuitLanguages CircuitLanguages.Preparation FiniteControl Relativized ReductionLanguages

abbrev Phase := Fin 7
abbrev Glyph := Fin 4 → Bool
abbrev Tape := ℤ → Glyph
def ctrl (p : Phase) : Fin 7 → Bool := registers p (fun i : Fin 0 => i.elim0)

structure Edit where
  phase : Phase
  src : Fin 3
  bank : Fin 3
  count : Fin 3
  digit : Digit := none
  ticket : Bool := false

def route (ph : Phase) (src bank counter : Glyph) : Option Edit :=
  match ph.val with
  | 0 => if src 0 then some {phase:=0,src:=2,bank:=1,count:=2,ticket:=true}
    else some {phase:=1,src:=2,bank:=1,count:=0}
  | 1 => if counter 2 then some {phase:=1,src:=2,bank:=1,count:=0}
    else some {phase:=2,src:=1,bank:=1,count:=2}
  | 2 => if src 1 then some {phase:=3,src:=2,bank:=2,count:=1,digit:=some (true,src 0)}
    else some {phase:=5,src:=1,bank:=0,count:=1}
  | 3 => if counter 2 then some {phase:=3,src:=1,bank:=2,count:=2,digit:=some (false,false)}
    else some {phase:=4,src:=1,bank:=1,count:=0}
  | 4 => if counter 2 then some {phase:=4,src:=1,bank:=1,count:=0}
    else some {phase:=2,src:=1,bank:=1,count:=2}
  | 5 => if bank 2 then some {phase:=5,src:=1,bank:=0,count:=1}
    else some {phase:=6,src:=1,bank:=2,count:=1}
  | _ => none

def tick : Glyph := fun b => decide (b=2)
def writes (e : Edit) (v : Fin 5 → Glyph) : Fin 5 → Glyph :=
  let emit_ (i : Fin 5) := e.digit.elim (v i) (fun d => symbol.put (some d))
  ![v 0,emit_ 1,emit_ 2,v 3,if e.ticket then tick else v 4]
def action (e : Edit) (v : Fin 5 → Glyph) : Action 7 5 4 :=
  ⟨ctrl e.phase,writes e v,![e.src,e.bank,e.bank,1,e.count]⟩
def program (v : Query 7 5 4 → Bool) :=
  let ports := fun i b => v (.inr (i,b))
  (route (phase (q:=0) (v ∘ Sum.inl)) (ports 0) (ports 1) (ports 4)).map (fun e => action e ports)
def machine : Machine 7 5 4 := ⟨Vector.ofFn (fun i => program (decodeKey i))⟩

def sourceGlyph (x : List Bool) (z : ℤ) : Glyph :=
  ![RawWriter.sourceCell (Fields.word x) z 0,RawWriter.sourceCell (Fields.word x) z 1,false,false]
def digitFile (fs : List Digit) (z : ℤ) := symbol.put (sym none fs z)
def frame (ph : Phase) (x : List Bool) (i : ℤ) (fs : List Digit) (j : ℤ) (n : ℕ) (h : ℤ) : Config 7 5 4 :=
  ⟨ctrl ph,![i,j,j,0,h],![sourceGlyph x,digitFile fs,digitFile fs,fun _ _ => false,Repeat.tickets n]⟩
def look (C : Config 7 5 4) (i : Fin 5) := C.tape i (C.head i)
def appended (fs : List Digit) (d : Digit) := d.elim fs (fun z => fs++[some z])
def moreTickets (n : ℕ) (yes : Bool) := if yes then n+1 else n

theorem instruction (ph : Phase) (x : List Bool) (i : ℤ) (fs : List Digit) (j : ℤ) (n : ℕ) (h : ℤ) :
    let C := frame ph x i fs j n h
    Repeat.fetch machine C = (route ph (sourceGlyph x i) (digitFile fs j) (Repeat.tickets n h)).map (fun e => action e (look C)) := by
  dsimp only
  rw [machine,Repeat.lookup_table,program]
  change (route (phase (q:=0) (ctrl ph)) _ _ _).map _ = _
  rw [show phase (q:=0) (ctrl ph)=ph from phase_exact ph (fun i : Fin 0 => i.elim0)]; rfl

theorem extendDigits (fs : List Digit) (j : ℤ) (d : Digit) (fresh : d.isSome=true → j=fs.length)
    (z : ℤ) (b : Fin 4) :
    (if z=j then d.elim (digitFile fs j) (fun a => symbol.put (some a)) b else digitFile fs z b) =
      digitFile (appended fs d) z b := by
  cases d with
  | none => by_cases h : z=j <;> simp [h,appended]
  | some d =>
    rw [fresh rfl]
    dsimp only [appended,Option.elim_some,digitFile]
    rw [sym_snoc]
    split <;> rfl

theorem extendCounter (n : ℕ) (h : ℤ) (ticket : Bool) (fresh : ticket=true → h=n) (z : ℤ) (b : Fin 4) :
    (if z=h then (if ticket then tick else Repeat.tickets n h) b else Repeat.tickets n z b) =
      Repeat.tickets (moreTickets n ticket) z b := by
  cases ticket with
  | false => by_cases yes : z=h <;> simp [yes,moreTickets]
  | true =>
    have at_ := fresh rfl
    by_cases same : z=h
    · subst z; rw [at_]; simp [tick,moreTickets,Repeat.tickets]
    · have eq_ : (0≤z ∧ z<(n+1:ℕ)) ↔ 0≤z ∧ z<n := by omega
      simp only [if_neg same,moreTickets,if_true,Repeat.tickets,eq_]

theorem one (ph : Phase) (x : List Bool) (i : ℤ) (fs : List Digit) (j : ℤ) (n : ℕ) (h : ℤ) (e : Edit)
    (go : route ph (sourceGlyph x i) (digitFile fs j) (Repeat.tickets n h) = some e)
    (dst : e.digit.isSome=true → j=fs.length) (cnt : e.ticket=true → h=n) :
    step machine (frame ph x i fs j n h) = frame e.phase x (i+displacement e.src)
      (appended fs e.digit) (j+displacement e.bank) (moreTickets n e.ticket) (h+displacement e.count) := by
  let C := frame ph x i fs j n h
  have inst : Repeat.fetch machine C = some (action e (look C)) := by rw [instruction,go]; rfl
  rw [Repeat.step_from inst]
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext s; fin_cases s <;> rfl
  · funext s z b; fin_cases s
    · change (if z=i then sourceGlyph x i b else sourceGlyph x z b) = sourceGlyph x z b
      by_cases eq_ : z=i <;> simp [eq_]
    · exact extendDigits fs j e.digit dst z b
    · exact extendDigits fs j e.digit dst z b
    · change (if z=0 then false else false)=false
      simp only [ite_self]
    · exact extendCounter n h e.ticket cnt z b

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader.one
