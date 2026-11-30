import Paper7.QuadraticVerifierPhysicalReplayMachine

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open WordSimulation.MultiTape Interpreter RecordSource StreamCode

def at_ (mode : Mode) (p i : ℤ) (a b : Bool) (m : ℤ→Bool):Image:=⟨⟨mode,a,b⟩,p,i,m⟩

theorem walks (f : ℤ→Sym) (mode next_ : Mode) (p i : ℤ) (a b : Bool) (m : ℤ→Bool) (dx dy : Fin 3)
    (h:rule ⟨mode,a,b⟩ (f p) (m i) (decide (i=0))=some (walk ⟨mode,a,b⟩ next_ dx dy)):
    Travel f (at_ mode p i a b m) (at_ next_ (p+displacement dx) (i+displacement dy) a b m) 1:=
  one f (at_ mode p i a b m) _ h

theorem forward (f : ℤ→Sym) (n : ℕ) (p i : ℤ) (a b : Bool) (m : ℤ→Bool)
    (ticks:∀j : Fin n,f (p+j.val)=.tick):
    Travel f (at_ .forward p i a b m) (at_ .forward (p+n) (i+n) a b m) n:=by
  induction n generalizing p i with
  | zero=>simp [Travel,run]
  | succ n ih=>
    have first:f p=.tick:=by simpa only [Fin.val_zero,Nat.cast_zero,add_zero] using ticks 0
    have one_:=walks f .forward .forward p i a b m 2 2 (by rw [first];rfl)
    have tail (j : Fin n):f (p+1+j.val)=.tick:=by
      have h:=ticks j.succ
      have idx:(j.succ.val:ℤ)=j.val+1:=by change ((j.val+1:ℕ):ℤ)=_;push_cast;rfl
      rw [idx] at h;convert h using 2;omega
    have next_:=ih (p+1) (i+1) tail
    have r:=trans one_ next_
    simpa only [show displacement 2=1 from rfl,Nat.cast_succ,Nat.add_comm 1 n,add_assoc,add_comm 1 (n:ℤ)] using r

theorem back (f : ℤ→Sym) (n : ℕ) (p : ℤ) (a b : Bool) (m : ℤ→Bool):
    Travel f (at_ .back p n a b m) (at_ .head p 0 a b m) (n+1):=by
  induction n with
  | zero=>
    have h:=walks f .back .head p 0 a b m 1 1 (by cases f p <;>rfl)
    simpa only [show displacement 1=0 from rfl,add_zero,Nat.cast_zero] using h
  | succ n ih=>
    have neq:(n:ℤ)+1≠0:=by omega
    have one_:=walks f .back .back p (n+1:ℕ) a b m 1 0 (by cases f p <;>simp [rule,neq])
    have path:Travel f (at_ .back p ((n+1:ℕ):ℤ) a b m) (at_ .back p n a b m) 1:=by
      simpa only [show displacement 1=0 from rfl,show displacement 0=(-1) from rfl,add_zero,Nat.cast_succ,add_neg_cancel_right] using one_
    simpa only [Nat.add_comm 1 (n+1)] using trans path ih

def regA (op : Op) (a x : Bool):Bool:=if op=.loadA then x else a
def regB (op : Op) (b x : Bool):Bool:=if op=.loadB then x else b
def store (op : Op) (a b : Bool) (i : ℕ) (m : ℤ→Bool):ℤ→Bool:=
  match op with
  | .write l=>Function.update m i (truth l a b)
  | _=>m

theorem fetch (f : ℤ→Sym) (op : Op) (j : ℕ) (p : ℤ) (a b : Bool) (m : ℤ→Bool)
    (loaded:Printer.Loaded f p (record ⟨j,.plain op⟩)):
    Travel f (at_ .head p 0 a b m) (at_ .head (p+(j+2:ℕ)) 0 (regA op a (m j)) (regB op b (m j)) (store op a b j m)) (2*j+3):=by
  obtain ⟨start,ticks,last⟩:=Printer.record_parts f p ⟨j,.plain op⟩ loaded
  have first:=walks f .head .forward p 0 a b m 2 1 (by rw [start];rfl)
  have step1:Travel f (at_ .head p 0 a b m) (at_ .forward (p+1) 0 a b m) 1:=by
    simpa only [show displacement 2=1 from rfl,show displacement 1=0 from rfl,add_zero] using first
  have scan:=forward f j (p+1) 0 a b m ticks
  simp only [zero_add] at scan
  let mid:=p+1+(j:ℤ)
  have applied:=one f (at_ .forward mid j a b m) (call ⟨.forward,a,b⟩ op (m j)) (by
    change rule _ (f (p+1+(j:ℤ))) _ _=_;rw [last];rfl)
  have execution:Travel f (at_ .forward mid j a b m) (at_ .back (mid+1) j (regA op a (m j)) (regB op b (m j)) (store op a b j m)) 1:=by
    cases op <;>simpa only [after,at_,call,modify,regA,regB,store,show displacement 2=1 from rfl,
      show displacement 1=0 from rfl,add_zero] using applied
  have zs:=back f j (mid+1) (regA op a (m j)) (regB op b (m j)) (store op a b j m)
  have done_:=trans (trans (trans step1 scan) execution) zs
  have pc:mid+1=p+(j+2:ℕ):=by dsimp [mid];omega
  have time_:1+j+1+(j+1)=2*j+3:=by omega
  rw [pc,time_] at done_;exact done_

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay.fetch

