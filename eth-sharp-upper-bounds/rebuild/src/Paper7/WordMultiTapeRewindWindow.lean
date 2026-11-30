import Paper7.WordMultiTapeStreaming

/-! A returned append head is just past the file's terminal glyph.
Skip that glyph, scan the body backwards, then stop at its origin. The
search uses an actual left sentinel, preserves all tape bits and other
heads, and halts without receiving the file length as a machine input. -/
namespace Paper7.WordSimulation.MultiTape.RewindWindow
open DNNF.OrdinaryFile.Writer

inductive Phase where | enter | skip | scan | done
def number : Phase→Fin 4 | .enter=>0 | .skip=>1 | .scan=>2 | .done=>3
def mode (i : Fin 4) : Phase := match i.val with | 0=>.enter | 1=>.skip | 2=>.scan | _=>.done
def glyph (p : Phase) := bits (BitVec.ofFin (number p) : BitVec 2)
def sense (v : Fin 2→Bool) := mode (bitWord v).toFin

theorem recover_mode (p : Phase) : sense (glyph p)=p:=by rw [sense,glyph,bitWord_bits,BitVec.toFin_ofFin];cases p <;> rfl

def decideMove : Phase→Bool→Option (Phase×Fin 3)
  | .enter,_=>some (.skip,0)
  | .skip,_=>some (.scan,0)
  | .scan,false=>some (.scan,0)
  | .scan,true=>some (.done,2)
  | .done,_=>none

def action (focus : Fin k) (v : Query 2 k b→Bool) (r : Phase×Fin 3) : Action 2 k b :=
  ⟨glyph r.1,fun i j=>v (.inr (i,j)),fun i=>if i=focus then r.2 else 1⟩

def machine (focus : Fin k) (blank : (Fin b→Bool)→Bool) : Machine 2 k b :=
  ⟨Vector.ofFn (fun i=>let v:=decodeKey i
    (decideMove (sense (v ∘ Sum.inl)) (blank (fun j=>v (.inr (focus,j))))).map (action focus v))⟩

def frame (C : Config q k b) (focus : Fin k) (ph : Phase) (p : ℤ) : Config 2 k b :=
  ⟨glyph ph,fun i=>if i=focus then p else C.head i,C.tape⟩

def entry (C : Config q k b) := (⟨glyph .enter,C.head,C.tape⟩ : Config 2 k b)

theorem table (C : Config q k b) (focus : Fin k) (blank : (Fin b→Bool)→Bool) (ph : Phase) (p : ℤ) :
    let D:=frame C focus ph p
    (machine focus blank).table[code (read D)]=(decideMove ph (blank (C.tape focus p))).map (action focus (read D)) := by
  dsimp only
  change (Vector.ofFn _)[(code (read (frame C focus ph p))).val]=_
  rw [Vector.getElem_ofFn,decode_code]
  change (decideMove (sense (glyph ph)) (blank (C.tape focus (if focus=focus then p else C.head focus)))).map _=_
  rw [recover_mode,if_pos rfl]

theorem one (C : Config q k b) (i : Fin k) (blank : (Fin b→Bool)→Bool) (ph : Phase) (p : ℤ) (t : Phase) (d : Fin 3)
    (edge : decideMove ph (blank (C.tape i p))=some (t,d)) :
    step (machine i blank) (frame C i ph p)=frame C i t (p+displacement d) := by
  let D:=frame C i ph p
  change applyAction (((machine i blank).table[code (read D)]).getD _) D=_
  rw [show (machine i blank).table[code (read D)]=_ from table C i blank ph p,edge]
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext j;by_cases e : j=i <;> simp [D,frame,action,e,displacement]
  · funext j z h
    change (if z=D.head j then D.tape j (D.head j) h else D.tape j z h)=C.tape j z h
    by_cases eq : z=D.head j
    · subst z;rw [if_pos rfl];rfl
    · rw [if_neg eq];rfl

def Runs (C : Config q k b) (i : Fin k) (blank : (Fin b→Bool)→Bool) (s : Phase) (p : ℤ) (n : ℕ) (t : Phase) (z : ℤ) :=
  run (machine i blank) (frame C i s p) n=frame C i t z

theorem scan (C : Config q k b) (i : Fin k) (blank : (Fin b→Bool)→Bool) (n : ℕ)
    (body : ∀j,j<n→blank (C.tape i (j:ℕ))=false) :
    Runs C i blank .scan ((n:ℤ)-1) n .scan (-1) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have eq : decideMove .scan (blank (C.tape i n))=some (.scan,0):=by rw [body n (by omega)];rfl
    have A:=one C i blank .scan n .scan 0 eq
    have B:=ih (fun j h=>body j (by omega))
    change run _ _ n=_ at B
    have start : ((n+1:ℕ):ℤ)-1=n:=by omega
    have n1 : n+1=1+n:=by omega
    change run _ _ (n+1)=_
    rw [start,n1,RecordSource.Printer.run_add]
    change run _ (step (machine i blank) (frame C i .scan n)) n=_
    rw [A];exact B

theorem recover (C : Config q k b) (i : Fin k) (blank : (Fin b→Bool)→Bool) (n : ℕ)
    (atEnd : C.head i=(n:ℤ)+1) (body : ∀j,j<n→blank (C.tape i (j:ℕ))=false) (sentinel : blank (C.tape i (-1))=true) :
    let R:=run (machine i blank) (entry C) (n+3)
    R.head i=0 ∧ R.tape=C.tape ∧ (∀j,j≠i→R.head j=C.head j) ∧ (machine i blank).table[code (read R)]=none := by
  have init : entry C=frame C i .enter ((n:ℤ)+1):=by
    apply Config.mk.injEq .. |>.mpr
    exact ⟨rfl,funext (fun j=>by by_cases h : j=i <;> simp_all),rfl⟩
  have A:=one C i blank .enter ((n:ℤ)+1) .skip 0 rfl
  have B:=one C i blank .skip n .scan 0 rfl
  have D:=one C i blank .scan (-1) .done 2 (by rw [sentinel];rfl)
  have done:=scan C i blank n body
  change run _ _ n=_ at done
  have nsteps : n+3=(1+1+n)+1:=by omega
  have p : (n:ℤ)+1+displacement 0=n:=by simp [displacement]
  have zero : (-1:ℤ)+displacement 2=0:=by decide
  have path : run (machine i blank) (entry C) (n+3)=frame C i .done 0:=by
    rw [init,nsteps,RecordSource.Printer.run_add,RecordSource.Printer.run_add]
    let M:=machine i blank
    change step M (run M (step M (step M (frame C i .enter ((n:ℤ)+1)))) n)=_
    rw [A,p,B]
    change step M (run M (frame C i .scan ((n:ℤ)-1)) n)=_
    rw [done,D,zero]
  dsimp only
  rw [path]
  refine ⟨by simp [frame],rfl,fun j h=>by simp [frame,h],?_⟩
  rw [table];rfl

end Paper7.WordSimulation.MultiTape.RewindWindow
#print axioms Paper7.WordSimulation.MultiTape.RewindWindow.recover
