import Paper7.CircuitOracleCountStreamsRun
import Paper7.CircuitOracleCountLocalPath

/-! The reusable oracle machine executes each actual local transition
of a verified fragment while preserving its independent output tape. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.Streams
open WordSimulation.MultiTape

theorem followed {src : Code r p} {dest : Code r q} (f : Fin p→Fin q)
    (match_ : ∀i sn e,src.fetch i sn=.move e→dest.fetch (f i) sn=route f (.move e))
    (x : Input) (A : Word→Bool) {s z : State r p} {n : ℕ} (path : Path src x s z n) (out : Word) (elapsed : ℕ) :
    (machine dest).execute A elapsed (active x (relabel f s) out) n=active x (relabel f z) out := by
  induction path generalizing elapsed with
  | empty=>rfl
  | @next s z e t op _ ih=>
    let lifted : Edit r q := ⟨f e.dest,e.input,e.counter,e.emit⟩
    have h : dest.fetch (relabel f s).pc (snapshot x (relabel f s))=.move lifted := match_ _ _ _ op
    have physical_ := edited dest x (relabel f s) out A elapsed lifted h
    change (machine dest).execute A (elapsed+1) ((machine dest).tick A elapsed (active x (relabel f s) out)) t=_
    exact (congrArg (fun C=>(machine dest).execute A (elapsed+1) C t) physical_).trans (ih (elapsed+1))

theorem fragment {src : Piece r} {dest : Code r q} (f : Fin src.phases→Fin q) (pure : Local src.code)
    (match_ : ∀i sn e,src.code.fetch i sn=.move e→dest.fetch (f i) sn=route f (.move e))
    (x : Input) (A : Word→Bool) (s t : Data r) (B : ℕ) (trace : Runs src x A s t B) (out : Word) (elapsed : ℕ) :
    ∃j,src.code.fetch j (snapshot x (t.atPC j))=.stop ∧ ∃u≤B,
      (machine dest).execute A elapsed (active x (s.atPC (f src.code.first)) out) u=active x (t.atPC (f j)) out := by
  obtain ⟨j,v,price,equality,done⟩ := trace
  obtain ⟨u,lim,path⟩ := path_of_steps src.code pure x A (s.atPC src.code.first) v
  have finalPath : Path src.code x (s.atPC src.code.first) (t.atPC j) u := equality ▸ path
  exact ⟨j,done,u,lim.trans price,followed f match_ x A finalPath out elapsed⟩

end Paper7.CircuitLanguages.Relativized.Counter.Streams
#print axioms Paper7.CircuitLanguages.Relativized.Counter.Streams.fragment
