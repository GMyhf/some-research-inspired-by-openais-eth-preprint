import Paper7.WordMultiTapeCursorHalt

/-! A terminal pass can be replaced by a genuine halting transition table
without changing any bounded run, when its declared terminal states have
no further effect. This applies also to runs extended beyond the halt. -/
namespace Paper7.WordSimulation.MultiTape

theorem same_runs (M H : Machine q k b) (cfg : S→Config q k b) (next : S→S)
    (one : ∀s,step M (cfg s)=cfg (next s)) (other : ∀s,step H (cfg s)=cfg (next s)) (s : S) (n : ℕ) :
    run H (cfg s) n=run M (cfg s) n := by
  have path : ∃z,run H (cfg s) n=cfg z ∧ run M (cfg s) n=cfg z:=by
    induction n with
    | zero=>exact ⟨s,rfl,rfl⟩
    | succ n ih=>
      obtain ⟨p,h,j⟩:=ih
      exact ⟨next p,(congrArg (step H) h).trans (other p),(congrArg (step M) j).trans (one p)⟩
  obtain ⟨_,h,g⟩:=path;exact h.trans g.symm

namespace Streaming

def haltMachine (S : Schema Q X Y Z q b) (stop : Q→Bool) : Machine q 3 b :=
  ⟨Vector.ofFn (fun i=>let v:=decodeKey i
    if stop (S.register.get (v ∘ Sum.inl)) then none else some (command S v))⟩

theorem halt_table (S : Schema Q X Y Z q b) (stop : Q→Bool) (f : ℤ→X) (g : ℤ→Y) (s : State Q Z) :
    (haltMachine S stop).table[code (read (config S f g s))]=
      if stop s.mode then none else some (command S (read (config S f g s))) := by
  change (Vector.ofFn _)[(code (read (config S f g s))).val]=_
  rw [Vector.getElem_ofFn,decode_code];dsimp only
  exact congrArg (fun ph=>if stop ph then none else some (command S (read (config S f g s)))) (S.register.exact s.mode)

theorem halt_run (S : Schema Q X Y Z q b) (stop : Q→Bool)
    (still : ∀m x y,stop m=true→S.transition m x y=⟨m,1,1,none⟩)
    (f : ℤ→X) (g : ℤ→Y) (s : State Q Z) (n : ℕ) :
    run (haltMachine S stop) (config S f g s) n=run (machine S) (config S f g s) n := by
  apply same_runs _ _ (config S f g) (fun t=>next S t (f t.left) (g t.right)) (one S f g)
  intro t
  cases e : stop t.mode with
  | false=>
    have table : (machine S).table[code (read (config S f g t))]=some (command S (read (config S f g t))) := by
      change (Vector.ofFn _)[(code (read (config S f g t))).val]=_;rw [Vector.getElem_ofFn,decode_code]
    apply Eq.trans _ (one S f g t)
    unfold step result;rw [halt_table,e,table];rfl
  | true=>
    have end_ : (haltMachine S stop).table[code (read (config S f g t))]=none:=by rw [halt_table,e];rfl
    rw [MultiTape.halted _ _ end_]
    apply congrArg (config S f g)
    cases t with | mk m p r xs=>simp [next,still m _ _ e,displacement]

end Streaming
namespace Cursors

theorem halt_run (M : Driver Q X Z q k b) (stop : Q→Bool)
    (still : ∀m x,stop m=true→M.transition m x=⟨m,fun _=>1,none⟩)
    (f : Fin k→ℤ→X) (s : State Q Z k) (n : ℕ) :
    run (haltMachine M (fun m _=>stop m)) (frame M f s) n=run (machine M) (frame M f s) n := by
  apply same_runs _ _ (frame M f) (fun t=>advance t (M.transition t.mode (fun i=>f i (t.heads i)))) (one M f)
  intro t
  cases e : stop t.mode with
  | false=>exact active_one M (fun m _=>stop m) f t e
  | true=>
    rw [MultiTape.halted _ _ (inactive M (fun m _=>stop m) f t e)]
    apply congrArg (frame M f)
    cases t with | mk m hs xs=>simp [advance,still m _ e,displacement]

end Cursors
end Paper7.WordSimulation.MultiTape
#print axioms Paper7.WordSimulation.MultiTape.Streaming.halt_run
#print axioms Paper7.WordSimulation.MultiTape.Cursors.halt_run
