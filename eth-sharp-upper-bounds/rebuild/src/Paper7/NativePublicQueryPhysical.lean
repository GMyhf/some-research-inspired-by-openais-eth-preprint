import Paper7.NativePublicQueryGenerate

/-! Fixed ordinary two-pass query generation from the actual source
file. All heads start at zero and every work/output cell starts blank. -/
namespace Paper7.NativeBoolean.ParameterStream
open WordSimulation WordSimulation.MultiTape CounterCode Stmt Emitter
open RawFamily (bits fit)

def machine (H T : Printer Symbol (k+1)) (hk:k≤123):=
  Fold.Replay.device (bits (measure (k:=k) (scratch H T))) (bits (generate H T))
    (alphabet (by omega:k+1≤124)) digits .blank (measure (k:=k) (scratch H T)) (generate H T)

def boot (H T : Printer Symbol (k+1)) (hk:k≤123) (v : Fin k→ℕ) (pre : List Bool):=
  Fold.Replay.start (bits (measure (k:=k) (scratch H T))) (bits (generate H T))
    (k+1+scratch H T) (alphabet (by omega:k+1≤124)) (sourceFile v pre)

def outputTape (H T : Printer Symbol (k+1)):=Fin.last (k+1+scratch H T+1)

def Produced (H T : Printer Symbol (k+1)) (hk:k≤123) (v : Fin k→ℕ) (pre : List Bool) (t : ℕ) : Prop:=
  let R:=MultiTape.run (machine H T hk) (boot H T hk v pre) t
  R.head (outputTape H T)=((output H T v pre).length:ℤ) ∧
  (∀z,R.tape (outputTape H T) z=digits (Streaming.sym .blank (output H T v pre) z)) ∧
  (machine H T hk).table.get (code (read R))=none

theorem initial_heads (H T : Printer Symbol (k+1)) (hk:k≤123) (v : Fin k→ℕ) (pre : List Bool) :
    (boot H T hk v pre).head=fun _=>0:=rfl

theorem initial_source (H T : Printer Symbol (k+1)) (hk:k≤123) (v : Fin k→ℕ) (pre : List Bool) (z : ℤ) :
    (boot H T hk v pre).tape (Fold.Replay.focus (k+1+scratch H T)) z=
      (alphabet (by omega:k+1≤124)).put (Fold.disk (sourceFile v pre) z):=by
  simp [boot,Fold.Replay.start,Sequential.leftState,Fold.Replay.raw,Fold.Replay.media,Fold.Replay.focus]

theorem blank_work (H T : Printer Symbol (k+1)) (hk:k≤123) (v : Fin k→ℕ) (pre : List Bool)
    (j : Fin (k+1+scratch H T)) (z : ℤ) :
    (boot H T hk v pre).tape j.castSucc.castSucc z=fun _=>false:=by
  simp [boot,Fold.Replay.start,Sequential.leftState,Fold.Replay.raw,Fold.Replay.media]

theorem blank_output (H T : Printer Symbol (k+1)) (hk:k≤123) (v : Fin k→ℕ) (pre : List Bool) (z : ℤ) :
    (boot H T hk v pre).tape (outputTape H T) z=fun _=>false:=by
  simp [boot,outputTape,Fold.Replay.start,Sequential.leftState,Fold.Replay.raw,Fold.Replay.media]

theorem produced (H T : Printer Symbol (k+1)) (hk:k≤123) (v : Fin k→ℕ) (pre : List Bool)
    (N : ℕ) (bound : ∀i,dimensions v pre i≤N) :
    ∃t,t≤(sourceFile v pre).length*(3+(price H T).eval N)+6 ∧ Produced H T hk v pre t:=by
  obtain ⟨n,hn,generated⟩:=original_generate H T v pre N bound
  have measured:=original_measure (k:=k) (scratch H T) v pre
  obtain ⟨t,ht,heads,tapes_,halt⟩:=Fold.Replay.physical
    (bits (measure (k:=k) (scratch H T))) (bits (generate H T))
    (alphabet (by omega:k+1≤124)) digits .blank blank_digits (measure (k:=k) (scratch H T)) (generate H T)
    (fit _) (fit _) (sourceFile v pre) measured generated
  change (MultiTape.run (machine H T hk) (boot H T hk v pre) t).head=_ at heads
  change (MultiTape.run (machine H T hk) (boot H T hk v pre) t).tape=_ at tapes_
  refine ⟨t,?_,?_,?_,halt⟩
  · rw [Nat.mul_add]
    omega
  · rw [heads]
    simp [outputTape,Fold.Replay.snapshot,Fold.frame,Cursors.frame,Fold.state,Store.atPC,store]
  · intro z
    rw [tapes_]
    simp [outputTape,Fold.Replay.snapshot,Fold.frame,Cursors.frame,Fold.driver,Fold.compiler,Fold.state,Store.atPC,store]

theorem source_bounds (v:Fin k→ℕ) (pre:List Bool):∀i,dimensions v pre i≤(sourceFile v pre).length:=by
  intro i
  have len:(sourceFile v pre).length=(RawFamily.header (extend v 0) k (by omega)).length+1+pre.length+1:=by
    simp only [sourceFile,List.length_append,List.length_cons,List.length_nil,List.length_map]
  rw [len]
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp only [dimensions,extend,Fin.lastCases_last];omega
  · have h:=RawFamily.parameters_fit (extend v 0) k (by omega) j.castSucc j.isLt
    simp only [extend,Fin.lastCases_castSucc] at h
    simp only [dimensions,extend,Fin.lastCases_castSucc];omega

def clock (H T:Printer Symbol (k+1)):Fee:=
  .add (.mul .input (.add (.fixed 3) (price H T))) (.fixed 6)

theorem uniform (H T:Printer Symbol (k+1)) (hk:k≤123):∃C e:ℕ,∀(v:Fin k→ℕ) (pre:List Bool),
    ∃t,t≤C*((sourceFile v pre).length+1)^e ∧ Produced H T hk v pre t:=by
  obtain ⟨C,e,polynomial⟩:=(clock H T).polynomial
  refine ⟨C,e,?_⟩
  intro v pre
  obtain ⟨t,ht,done⟩:=produced H T hk v pre (sourceFile v pre).length (source_bounds v pre)
  exact ⟨t,ht.trans (polynomial _),done⟩

theorem produced_length (H T : Printer Symbol (k+1)) (hk:k≤123) (v : Fin k→ℕ) (pre : List Bool) (t : ℕ)
    (done : Produced H T hk v pre t) : (output H T v pre).length≤t:=by
  have h:=(reach (machine H T hk) (boot H T hk v pre) t (outputTape H T)).2
  change (MultiTape.run (machine H T hk) (boot H T hk v pre) t).head (outputTape H T)≤0+(t:ℤ) at h
  rw [done.1] at h
  omega

#print axioms uniform
end Paper7.NativeBoolean.ParameterStream
