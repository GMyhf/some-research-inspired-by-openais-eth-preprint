import Paper7.WordMultiTapeStreamingSweep

/-! Any fixed finite control may move an arbitrary fixed number of
read-only heads independently and append one physical output symbol.
A head on an origin-marked tape is a unary counter with an actual unit
increment, decrement and zero test. -/
namespace Paper7.WordSimulation.MultiTape.Cursors
open Streaming

structure Rule (Q Z : Type) (k : ℕ) where
  mode : Q
  moves : Fin k→Fin 3
  emit : Option Z

structure State (Q Z : Type) (k : ℕ) where
  mode : Q
  heads : Fin k→ℤ
  out : List Z

structure Driver (Q X Z : Type) (q k b : ℕ) where
  register : Alphabet Q q
  letter : Alphabet X b
  output : Z→Fin b→Bool
  blank : Z
  transition : Q→(Fin k→X)→Rule Q Z k

variable (M : Driver Q X Z q k b)

def frame (tapes : Fin k→ℤ→X) (s : State Q Z k) : Config q (k+1) b :=
  ⟨M.register.put s.mode,Fin.lastCases (s.out.length:ℤ) s.heads,
    Fin.lastCases (fun z=>M.output (sym M.blank s.out z)) (fun i z=>M.letter.put (tapes i z))⟩

def advance (s : State Q Z k) (r : Rule Q Z k) : State Q Z k :=
  ⟨r.mode,fun i=>s.heads i+displacement (r.moves i),s.out++r.emit.toList⟩

def reads (v : Query q (k+1) b→Bool) :=
  M.transition (M.register.get (v ∘ Sum.inl)) (fun i=>M.letter.get (fun j=>v (.inr (i.castSucc,j))))

def command (v : Query q (k+1) b→Bool) : Action q (k+1) b :=
  let r:=reads M v
  ⟨M.register.put r.mode,Fin.lastCases (r.emit.elim (fun j=>v (.inr (Fin.last k,j))) M.output)
    (fun i j=>v (.inr (i.castSucc,j))),Fin.lastCases (if r.emit.isSome then 2 else 1) r.moves⟩

def machine : Machine q (k+1) b := ⟨Vector.ofFn (fun i=>some (command M (decodeKey i)))⟩

theorem decoded (f : Fin k→ℤ→X) (s : State Q Z k) :
    reads M (read (frame M f s))=M.transition s.mode (fun i=>f i (s.heads i)) := by
  unfold reads
  congr 1
  · exact M.register.exact _
  · funext j
    simpa only [read,frame,Sum.elim_inr,Fin.lastCases_castSucc] using M.letter.exact (f j (s.heads j))

theorem one (f : Fin k→ℤ→X) (s : State Q Z k) :
    step (machine M) (frame M f s)=frame M f (advance s (M.transition s.mode (fun i=>f i (s.heads i)))) := by
  let C:=frame M f s
  let r:=M.transition s.mode (fun i=>f i (s.heads i))
  have table : (machine M).table[code (read C)]=some (command M (read C)) := by
    change (Vector.ofFn _)[(code (read C)).val]=_
    rw [Vector.getElem_ofFn,decode_code]
  change applyAction (((machine M).table[code (read C)]).getD _) C=_
  rw [table]
  simp only [Option.getD_some,command,show reads M (read C)=r from decoded ..]
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [C,frame,Fin.lastCases_last,advance]
      change (s.out.length:ℤ)+displacement (if r.emit.isSome then 2 else 1)=((s.out++r.emit.toList).length:ℤ)
      cases r.emit <;> simp [displacement]
    · simp only [C,frame,Fin.lastCases_castSucc,advance]
      rfl
  · funext i z j
    refine Fin.lastCases ?_ (fun h=>?_) i
    · simp only [C,frame,read,Sum.elim_inr,Fin.lastCases_last,advance]
      change (if z=(s.out.length:ℤ) then r.emit.elim (M.output (sym M.blank s.out s.out.length)) M.output j else M.output (sym M.blank s.out z) j)=
        M.output (sym M.blank (s.out++r.emit.toList) z) j
      cases r.emit <;> by_cases e : z=(s.out.length:ℤ) <;> simp [e,sym_snoc]
    · simp only [C,frame,read,Sum.elim_inr,Fin.lastCases_castSucc,advance]
      by_cases e : z=s.heads h <;> simp [e]

def Runs (f : Fin k→ℤ→X) (s : State Q Z k) (n : ℕ) (t : State Q Z k) :=
  run (machine M) (frame M f s) n=frame M f t

theorem Runs.chain {f : Fin k→ℤ→X} {s t u : State Q Z k} {n m : ℕ} (a : Runs M f s n t) (b : Runs M f t m u) :
    Runs M f s (n+m) u := by unfold Runs at *;rw [RecordSource.Printer.run_add,a,b]

theorem single (f : Fin k→ℤ→X) (s : State Q Z k) : Runs M f s 1 (advance s (M.transition s.mode (fun i=>f i (s.heads i)))):=one ..

end Paper7.WordSimulation.MultiTape.Cursors
#print axioms Paper7.WordSimulation.MultiTape.Cursors.one
