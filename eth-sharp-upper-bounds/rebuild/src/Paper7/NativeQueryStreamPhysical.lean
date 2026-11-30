import Paper7.NativeQueryStreamGenerate

/-! Fixed ordinary two-pass query generation from the actual source
file. All heads start at zero and every work/output cell starts blank. -/
namespace Paper7.NativeBoolean.QueryStream
open WordSimulation WordSimulation.MultiTape CounterCode Stmt Emitter
open NativeArithmeticFile.Transpose (controlBits control_fits alphabet)

def machine (H T : Printer Symbol 5):=
  Fold.Replay.device (controlBits (measure (scratch H T))) (controlBits (generate H T))
    alphabet digits .blank (measure (scratch H T)) (generate H T)

def boot (H T : Printer Symbol 5) (v : Fin 4→ℕ) (pre : List Bool):=
  Fold.Replay.start (controlBits (measure (scratch H T))) (controlBits (generate H T))
    (5+scratch H T) alphabet (sourceFile v pre)

def outputTape (H T : Printer Symbol 5):=Fin.last (5+scratch H T+1)

def Produced (H T : Printer Symbol 5) (v : Fin 4→ℕ) (pre : List Bool) (t : ℕ) : Prop:=
  let R:=MultiTape.run (machine H T) (boot H T v pre) t
  R.head (outputTape H T)=((output H T v pre).length:ℤ) ∧
  (∀z,R.tape (outputTape H T) z=digits (Streaming.sym .blank (output H T v pre) z)) ∧
  (machine H T).table.get (code (read R))=none

theorem initial_heads (H T : Printer Symbol 5) (v : Fin 4→ℕ) (pre : List Bool) :
    (boot H T v pre).head=fun _=>0:=rfl

theorem initial_source (H T : Printer Symbol 5) (v : Fin 4→ℕ) (pre : List Bool) (z : ℤ) :
    (boot H T v pre).tape (Fold.Replay.focus (5+scratch H T)) z=
      alphabet.put (Fold.disk (sourceFile v pre) z):=by
  simp [boot,Fold.Replay.start,Sequential.leftState,Fold.Replay.raw,Fold.Replay.media,Fold.Replay.focus]

theorem blank_work (H T : Printer Symbol 5) (v : Fin 4→ℕ) (pre : List Bool)
    (j : Fin (5+scratch H T)) (z : ℤ) :
    (boot H T v pre).tape j.castSucc.castSucc z=fun _=>false:=by
  simp [boot,Fold.Replay.start,Sequential.leftState,Fold.Replay.raw,Fold.Replay.media]

theorem blank_output (H T : Printer Symbol 5) (v : Fin 4→ℕ) (pre : List Bool) (z : ℤ) :
    (boot H T v pre).tape (outputTape H T) z=fun _=>false:=by
  simp [boot,outputTape,Fold.Replay.start,Sequential.leftState,Fold.Replay.raw,Fold.Replay.media]

theorem produced (H T : Printer Symbol 5) (v : Fin 4→ℕ) (pre : List Bool)
    (N : ℕ) (bound : ∀i,dimensions v pre i≤N) :
    ∃t,t≤(sourceFile v pre).length*(3+(price H T).eval N)+6 ∧ Produced H T v pre t:=by
  obtain ⟨n,hn,generated⟩:=original_generate H T v pre N bound
  have measured:=original_measure (scratch H T) v pre
  obtain ⟨t,ht,heads,tapes_,halt⟩:=Fold.Replay.physical
    (controlBits (measure (scratch H T))) (controlBits (generate H T))
    alphabet digits .blank blank_digits (measure (scratch H T)) (generate H T)
    (control_fits _) (control_fits _) (sourceFile v pre) measured generated
  change (MultiTape.run (machine H T) (boot H T v pre) t).head=_ at heads
  change (MultiTape.run (machine H T) (boot H T v pre) t).tape=_ at tapes_
  refine ⟨t,?_,?_,?_,halt⟩
  · rw [Nat.mul_add]
    omega
  · rw [heads]
    simp [outputTape,Fold.Replay.snapshot,Fold.frame,Cursors.frame,Fold.state,Store.atPC,store]
  · intro z
    rw [tapes_]
    simp [outputTape,Fold.Replay.snapshot,Fold.frame,Cursors.frame,Fold.driver,Fold.compiler,Fold.state,Store.atPC,store]

theorem source_length (v : Fin 4→ℕ) (pre : List Bool) :
    (sourceFile v pre).length=v 0+v 1+v 2+v 3+pre.length+2:=by
  simp only [sourceFile,List.length_append,List.length_replicate,List.length_map,
    List.length_cons,List.length_nil]
  omega

def clock (H T : Printer Symbol 5) : Fee:=
  .add (.mul (.add (.mul (.fixed 5) .input) (.fixed 2))
    (.add (.fixed 3) (price H T))) (.fixed 6)

theorem uniform (H T : Printer Symbol 5) : ∃C e : ℕ,∀(v : Fin 4→ℕ) (pre : List Bool) (N : ℕ),
    (∀i,dimensions v pre i≤N)→∃t,t≤C*(N+1)^e ∧ Produced H T v pre t:=by
  obtain ⟨C,e,polynomial⟩:=(clock H T).polynomial
  refine ⟨C,e,?_⟩
  intro v pre N bound
  obtain ⟨t,ht,done⟩:=produced H T v pre N bound
  have small : (sourceFile v pre).length≤5*N+2:=by
    rw [source_length]
    have vbound (i : Fin 4) : v i≤N:=by simpa only [dimensions,extend,Fin.lastCases_castSucc] using bound i.castSucc
    have pbound : pre.length≤N:=by simpa only [dimensions,extend,Fin.lastCases_last] using bound (Fin.last 4)
    have a:=vbound 0;have b:=vbound 1;have c:=vbound 2;have d:=vbound 3
    omega
  have paid : t≤(clock H T).eval N:=by
    change t≤(5*N+2)*(3+(price H T).eval N)+6
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ small) 6)
  exact ⟨t,paid.trans (polynomial N),done⟩

theorem produced_length (H T : Printer Symbol 5) (v : Fin 4→ℕ) (pre : List Bool) (t : ℕ)
    (done : Produced H T v pre t) : (output H T v pre).length≤t:=by
  have h:=(reach (machine H T) (boot H T v pre) t (outputTape H T)).2
  change (MultiTape.run (machine H T) (boot H T v pre) t).head (outputTape H T)≤0+(t:ℤ) at h
  rw [done.1] at h
  omega

#print axioms uniform
end Paper7.NativeBoolean.QueryStream
