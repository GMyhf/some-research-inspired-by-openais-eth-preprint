import Paper7.WordMultiTapeOpenRewind
import Paper7.WordMultiTapePreset

/-! The streaming compiler takes the physical record file with all heads
at zero. Before reading it, the machine makes its counter-origin mark on
an initially blank tape. It returns after writing an explicit terminator. -/
namespace Paper7.WordSimulation.MultiTape.RecordSource.StreamCode
open Guarded

def source (xs : List Fetch) := Streaming.sym empty (file xs)
def ops (xs : List Fetch) := xs.flatMap instructions

def raw (xs : List Fetch) : Config 1 3 7 :=
  ⟨fun _=>false,fun _=>0,![fun z=>Printer.symbol (source xs z),fun _ _=>false,fun _ _=>false]⟩
def mark : Fin 3→Option (Fin 7→Bool) := ![none,some (Printer.symbol .begin),none]
def start := modes.put .head
def ready := Sequential.machine (Preset.machine mark) machine start
def enter (xs : List Fetch) := Sequential.leftState start (raw xs)
def end_ (xs : List Fetch) := frame (source xs) (state .done (file xs).length 0 (ops xs++[.plain .halt]))

theorem marked (xs : List Fetch) :
    Sequential.transfer start (Preset.paint mark (raw xs))=frame (source xs) (state .head 0 0 []) := by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i;fin_cases i <;> rfl
  · funext i z j;fin_cases i
    · change (if z=0 then (none : Option (Fin 7→Bool)).getD (Printer.symbol (source xs z)) j else Printer.symbol (source xs z) j)=_
      split <;> rfl
    · change (if z=0 then Printer.symbol .begin j else false)=Printer.symbol (origin z) j
      by_cases e : z=0 <;> simp [origin,e,physical_blank]
    · change (if z=0 then false else false)=opGlyph (Streaming.sym (.plain .halt) [] z) j
      have e : Streaming.sym (Cmd.plain .halt) [] z=.plain .halt:=by simp [Streaming.sym]
      rw [e,ite_self]
      exact (congrFun physical_blank j).symm

theorem built (xs : List Fetch) :
    ∃u,u≤(xs.map price).sum+3 ∧ run ready (enter xs) u=Sequential.rightState (fun _=>true) (end_ xs) ∧
      ready.table[code (read (run ready (enter xs) u))]=none := by
  have loaded : Printer.Loaded (source xs) 0 (file xs):=by intro j;simp [source,Streaming.sym]
  have eof : source xs (file xs).length=empty:=by simp [source,Streaming.sym]
  have data:=complete (source xs) xs loaded eof
  have first : run (Preset.machine mark) (raw xs) 1=Preset.paint mark (raw xs):=Preset.one _ _ rfl
  have stop_ : (Preset.machine mark).table[code (read (run (Preset.machine mark) (raw xs) 1))]=none:=by rw [first];exact Preset.stopped ..
  obtain ⟨u,hu,path⟩:=Sequential.execute_by (Preset.machine mark) machine start start (raw xs) 1 ((xs.map price).sum+1) stop_
  rw [first,marked,data.1] at path
  refine ⟨u,by omega,path,?_⟩
  dsimp only [ready,enter]
  simp only [path,Sequential.right_stopped]
  exact data.2

theorem rewind_op (C : Config q k 7) (i : Fin k) (xs : List Fetch) (live : ∀x∈xs,x.instr≠.plain .halt)
    (head : C.head i=(ops xs).length+1) (data : ∀z,C.tape i z=opGlyph (Streaming.sym (.plain .halt) (ops xs++[.plain .halt]) z)) :
    let R:=run (RewindWindow.machine i blank) (RewindWindow.entry C) ((ops xs).length+3)
    R.head i=0 ∧ R.tape=C.tape ∧ (∀j,j≠i→R.head j=C.head j) ∧ (RewindWindow.machine i blank).table[code (read R)]=none := by
  apply RewindWindow.recover C i blank _ head
  · intro j hj
    rw [data,Streaming.sym_snoc,if_neg (by omega : (j:ℤ)≠(ops xs).length)]
    change blank (Printer.symbol (.call _))=false
    rw [detect]
    simp only [Streaming.sym,Int.natCast_nonneg,not_lt.mpr,↓reduceIte,Int.toNat_natCast,List.getElem?_eq_getElem hj,Option.getD_some,decide_eq_false_iff_not]
    intro e
    exact op_live xs live (Sym.call.inj e ▸ List.getElem_mem hj)
  · rw [data,show Streaming.sym (Cmd.plain .halt) (ops xs++[.plain .halt]) (-1)=.plain .halt by simp [Streaming.sym]]
    exact (detect empty).trans (by decide)

def back := RewindWindow.machine (2 : Fin 3) blank
def rewound := Sequential.machine ready back (RewindWindow.glyph .enter)
def initial (xs : List Fetch) := Sequential.leftState (RewindWindow.glyph .enter) (enter xs)

theorem from_records (xs : List Fetch) (live : ∀x∈xs,x.instr≠.plain .halt) :
    ∃t,t≤(xs.map price).sum+(ops xs).length+7 ∧
      let R:=run rewound (initial xs) t
      R.head 2=0 ∧ (∀z,R.tape 2 z=opGlyph (Guarded.tape (ops xs) z)) ∧ rewound.table[code (read R)]=none := by
  obtain ⟨u,hu,path,halt⟩:=built xs
  let P:=run ready (enter xs) u
  have head : P.head 2=(ops xs).length+1:=by
    change (run ready (enter xs) u).head 2=_
    rw [path]
    change (((ops xs)++[Cmd.plain .halt]).length:ℤ)=_
    simp
  have data (z : ℤ) : P.tape 2 z=opGlyph (Streaming.sym (.plain .halt) (ops xs++[.plain .halt]) z):=by
    change (run ready (enter xs) u).tape 2 z=_
    rw [path]
    rfl
  obtain ⟨atZero,kept,_,last⟩:=rewind_op P 2 xs live head data
  obtain ⟨t,ht,stop_,both⟩:=Sequential.stopped_composition ready back (RewindWindow.glyph .enter) (RewindWindow.glyph .enter)
    (enter xs) u ((ops xs).length+3) halt last
  let R:=run (RewindWindow.machine (2 : Fin 3) blank) (RewindWindow.entry P) ((ops xs).length+3)
  change run rewound (initial xs) t=Sequential.rightState P.register R at both
  have hR : R.head 2=0:=atZero
  have tR : R.tape=P.tape:=kept
  dsimp only
  refine ⟨t,by omega,?_,?_,stop_⟩
  · exact (congrArg (fun c=>c.head 2) both).trans hR
  · intro z
    have same : (run rewound (initial xs) t).tape 2 z=R.tape 2 z:=congrArg (fun c=>c.tape 2 z) both
    refine same.trans ((congrFun (congrFun tR 2) z).trans ((data z).trans ?_))
    rw [Streaming.sym_snoc]
    by_cases e : z=((ops xs).length:ℤ)
    · subst z;simp [Guarded.tape]
    · rw [if_neg e];rfl

end Paper7.WordSimulation.MultiTape.RecordSource.StreamCode
#print axioms Paper7.WordSimulation.MultiTape.RecordSource.StreamCode.from_records
