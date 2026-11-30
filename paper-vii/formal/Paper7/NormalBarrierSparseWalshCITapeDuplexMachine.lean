import Paper7.NormalBarrierQuotientStreamWorker

/-! An ordinary scan keeps its long input and append-only output on
separate tapes while a reusable ordinary subroutine updates a short
state. The reader may pause and the writer may skip an event, so a
single scan handles delimiters, carries and variable length records. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Duplex
open WordSimulation.MultiTape QuotientRecovery.Collection QuotientRecovery.WalshTape
open CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages
open CircuitLanguages.Preparation.Scratch (dataBit)
open QuotientRecovery.Collection.Stream (Worker Glyph Tape put keep)
abbrev Pc:=Fin 33
def subset (i:Fin k):Fin (k+2):=i.castSucc.succ
def sink (k:ℕ):Fin (k+2):=(Fin.last k).succ
def frame (ph:Pc) (C:Config q k 2) (source output:Tape) (i j:ℤ):Config (33+q) (k+2) 2:=
  ⟨registers ph C.register,Fin.cons i (Fin.snoc C.head j),Fin.cons source (Fin.snoc C.tape output)⟩
def localRead (v:Query (33+q) (k+2) 2→Bool):Query q k 2→Bool:=
  Sum.elim (fun i=>v (.inl (Fin.natAdd 33 i))) (fun h=>v (.inr (subset h.1,h.2)))
def lifted (a:Action q k 2) (ph:Pc) (src out:Glyph) (di dj:Fin 3):Action (33+q) (k+2) 2:=
  ⟨registers ph a.register,Fin.cons src (Fin.snoc a.write out),Fin.cons di (Fin.snoc a.move dj)⟩
structure Edit where
  pc:Pc
  head:Fin 3:=1
  take:Fin 3:=1
  give:Fin 3:=1
  set_:Option Bool:=none
  send:Option Bool:=none

def boot:List Bool:=[true,true,true,false,true,false,true,false,true,false,false]
def route (ph:Pc) (w x y:Glyph):Option Edit:=
  if i:ph.val<11 then some {pc:=⟨ph.val+1,by omega⟩,head:=if ph.val=10 then 0 else 2,set_:=boot[ph.val]?} else
  match ph.val with
  | 11=>if w 1 then some {pc:=11,head:=0} else some {pc:=12,head:=2}
  | 12=>some {pc:=13,head:=2}
  | 13=>some {pc:=14,head:=2}
  | 14=>some {pc:=15,head:=2}
  | 15=>some {pc:=16,head:=2,set_:=some (x 1)}
  | 16=>some {pc:=17,head:=2}
  | 17=>some {pc:=18,head:=0,set_:=some (x 0)}
  | 18=>if w 1 then some {pc:=18,head:=0} else some {pc:=19,head:=2}
  | 20=>some {pc:=21,head:=2}
  | 21=>some {pc:=22,head:=2}
  | 22=>some {pc:=if w 0 then 23 else 24,head:=2}
  | 23=>some {pc:=25,head:=2}
  | 24=>some {pc:=26,head:=2}
  | 25=>some {pc:=27,head:=2,give:=2,send:=some (w 0)}
  | 26=>some {pc:=27,head:=2}
  | 27=>some {pc:=28,head:=2}
  | 28=>some {pc:=29,head:=2,take:=if w 0 then 2 else 1}
  | 29=>some {pc:=30,head:=2}
  | 30=>if w 0 then some {pc:=31,give:=0} else some {pc:=11,head:=0}
  | 31=>if y 1 then some {pc:=31,give:=0} else some {pc:=32,give:=2}
  | _=>none

def edited (s:Option Bool) (g:Glyph):Glyph:=s.elim g dataBit
def quiet (m:Worker) (v:Query m.q m.k 2→Bool) (e:Edit):Action m.q m.k 2:=
  ⟨m.entry_,fun i=>if i=m.src then edited e.set_ (fun b=>v (.inr (i,b))) else fun b=>v (.inr (i,b)),
    fun i=>if i=m.src then e.head else 1⟩
def enact (m:Worker) (v:Query m.q m.k 2→Bool) (x y:Glyph) (e:Edit):=
  lifted (quiet m v e) e.pc x (edited e.send y) e.take e.give
def dispatch (m:Worker) (ph:Pc) (v:Query m.q m.k 2→Bool) (x y:Glyph):=
  if ph=19 then
    match m.machine.table[WordSimulation.MultiTape.code v] with
    | some a=>some (lifted a 19 x y 1 1)
    | none=>some (enact m v x y {pc:=20,head:=2})
  else (route ph (fun b=>v (.inr (m.src,b))) x y).map (enact m v x y)
def command (m:Worker) (v:Query (33+m.q) (m.k+2) 2→Bool):=
  dispatch m (phase (v ∘ Sum.inl)) (localRead v) (fun b=>v (.inr (0,b))) (fun b=>v (.inr (sink m.k,b)))
def machine (m:Worker):Machine (33+m.q) (m.k+2) 2:=⟨Vector.ofFn (fun i=>command m (decodeKey i))⟩

theorem read_frame (m:Worker) (ph:Pc) (C:Config m.q m.k 2) (x y:Tape) (i j:ℤ):
    Repeat.fetch (machine m) (frame ph C x y i j)=dispatch m ph (read C) (x i) (y j) := by
  rw [machine,Repeat.lookup_table,command]
  have local_:localRead (read (frame ph C x y i j))=read C:=by
    funext a;rcases a with h|⟨z,b⟩ <;> simp [localRead,frame,subset,WordSimulation.MultiTape.read,registers]
  have phase_:read (frame ph C x y i j)∘Sum.inl=registers ph C.register:=rfl
  have last:(fun b=>read (frame ph C x y i j) (.inr (sink m.k,b)))=y j:=by
    funext b;simp [WordSimulation.MultiTape.read,sink,frame]
  rw [local_,phase_,phase_exact,last];rfl

theorem act (ph next:Pc) (C:Config q k 2) (a:Action q k 2) (x y:Tape) (i j:ℤ)
    (g h:Glyph) (di dj:Fin 3):
    applyAction (lifted a next g h di dj) (frame ph C x y i j)=
      frame next (applyAction a C) (put x i g) (put y j h) (i+displacement di) (j+displacement dj) := by
  apply Config.mk.injEq .. |>.mpr;refine ⟨rfl,?_,?_⟩
  · funext p
    refine Fin.cases ?_ (fun r=>?_) p
    · rfl
    · refine Fin.lastCases ?_ (fun u=>?_) r <;> simp only [frame,lifted,applyAction,Fin.cons_succ,Fin.snoc_last,Fin.snoc_castSucc]
  · funext p z b
    refine Fin.cases ?_ (fun r=>?_) p
    · rfl
    · refine Fin.lastCases ?_ (fun u=>?_) r <;> simp only [frame,lifted,applyAction,put,Fin.cons_succ,Fin.snoc_last,Fin.snoc_castSucc]

theorem active (m:Worker) (C:Config m.q m.k 2) (x y:Tape) (i j:ℤ) (n:ℕ)
    (live:∀a<n,Repeat.fetch m.machine (run m.machine C a)≠none):
    run (machine m) (frame 19 C x y i j) n=frame 19 (run m.machine C n) x y i j := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [run,ih (fun a ha=>live a (by omega))]
    let S:=run m.machine C n
    have yes:=live n (by omega)
    cases found:Repeat.fetch m.machine S with
    | none=>exact False.elim (yes found)
    | some a=>
      have use:Repeat.fetch (machine m) (frame 19 S x y i j)=some (lifted a 19 (x i) (y j) 1 1):=by
        rw [read_frame];change (match Repeat.fetch m.machine S with | some a=>_ | none=>_)=_;rw [found]
      change step (machine m) (frame 19 S x y i j)=frame 19 (step m.machine S) x y i j
      rw [Repeat.step_from use,Repeat.step_from found,act,keep,keep]
      simp [displacement]

end Paper7.NormalBarrier.SparseWalshCI.Duplex
#print axioms Paper7.NormalBarrier.SparseWalshCI.Duplex.active

