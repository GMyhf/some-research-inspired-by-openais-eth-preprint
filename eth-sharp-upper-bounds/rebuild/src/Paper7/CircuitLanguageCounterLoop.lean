import Paper7.CircuitOracleCounterPieces

/-! Compile a loop over the actual input symbol and unary counter
origin markers. A guard transition and a return transition are counted
on every completed iteration. The body is arbitrary linked finite
code, including assembled integer-arithmetic programs. -/
namespace Paper7.CircuitLanguages.Preparation.Control
open Relativized Counter

def map_tick (f : Fin p→Fin q) (dest : Code r q) (src : Code r p) (x : ReductionLanguages.Input)
    (A : Word→Bool) (s : State r p) (linked : dest.fetch (f s.pc) (snapshot x s)=route f (src.fetch s.pc (snapshot x s))) :
    tick dest x A (relabel f s)=relabel f (tick src x A s) := by
  simp only [tick,show (relabel f s).pc=f s.pc from rfl,show snapshot x (relabel f s)=snapshot x s from rfl,linked]
  cases op : src.fetch s.pc (snapshot x s) with
  | stop | move => rfl
  | ask => cases v : A s.reversed.reverse <;> simp [route,relabel,v]

theorem returns {src : Code r p} {dest : Code r q} (f : Fin p→Fin q) (exitPC : Fin q)
    (x : ReductionLanguages.Input) (A : Word→Bool)
    (active : ∀s : State r p,src.fetch s.pc (snapshot x s)≠.stop →
      tick dest x A (relabel f s)=relabel f (tick src x A s))
    (transfer : ∀s : State r p,src.fetch s.pc (snapshot x s)=.stop →
      tick dest x A (relabel f s)=enter exitPC s)
    (s : State r p) (n : ℕ) (done : let d := steps src x A s n; src.fetch d.pc (snapshot x d)=.stop) :
    ∃t≤n+1,steps dest x A (relabel f s) t=enter exitPC (steps src x A s n) := by
  induction n generalizing s with
  | zero => exact ⟨1,le_rfl,transfer _ done⟩
  | succ n ih =>
    by_cases halt : src.fetch s.pc (snapshot x s)=.stop
    · rw [stopped_steps _ _ _ _ halt]
      exact ⟨1,by omega,transfer _ halt⟩
    · have next : steps src x A s (n+1)=steps src x A (tick src x A s) n := by
        rw [Nat.add_comm n 1,add_steps];rfl
      rw [next] at done ⊢
      obtain ⟨t,le,after⟩ := ih _ done
      exact ⟨1+t,by omega,by rw [add_steps];simp only [steps];rw [active _ halt,after]⟩

def top (p : ℕ) : Fin (1+p) := (0:Fin 1).castAdd p

def looping (guard : Snap r→Bool) (body : Code r p) : Code r (1+p) :=
  ⟨top p,top p,fun pc sn => Fin.addCases
    (fun _ => if guard sn then .move (idle (Fin.natAdd 1 body.first)) else .stop)
    (fun i => match body.fetch i sn with
      | .stop => .move (idle (top p))
      | op => route (Fin.natAdd 1) op) pc⟩

def loopPiece (guard : Snap r→Bool) (body : Piece r) : Piece r := Piece.ofCode (looping guard body.code)

def guardAt (g : Snap r→Bool) (x : ReductionLanguages.Input) (d : Data r) := g (snapshot x (d.atPC (0:Fin 1)))

theorem head_op (guard : Snap r→Bool) (body : Code r p) (sn : Snap r) :
    (looping guard body).fetch (top p) sn=if guard sn then .move (idle (Fin.natAdd 1 body.first)) else .stop := by
  simp [looping,top]

theorem sub_op (guard : Snap r→Bool) (body : Code r p) (i : Fin p) (sn : Snap r) :
    (looping guard body).fetch (Fin.natAdd 1 i) sn=match body.fetch i sn with
      | .stop => .move (idle (top p))
      | op => route (Fin.natAdd 1) op := by simp [looping]

theorem one_round (guard : Snap r→Bool) (body : Piece r) (x : ReductionLanguages.Input) (A : Word→Bool)
    (s t : Data r) (n : ℕ) (enabled : guardAt guard x s=true) (path : Runs body x A s t n) :
    ∃v≤n+2,steps (looping guard body.code) x A (s.atPC (top body.phases)) v=t.atPC (top body.phases) := by
  let c := looping guard body.code
  let f : Fin body.phases→Fin (1+body.phases) := Fin.natAdd 1
  obtain ⟨i,m,mb,execute,stopped⟩ := path
  have first : tick c x A (s.atPC (top body.phases))=relabel f (s.atPC body.code.first) := by
    have on : guard (snapshot x (s.atPC (top body.phases)))=true := enabled
    simp only [tick,show (s.atPC (top body.phases)).pc=top body.phases from rfl,
      show c=looping guard body.code from rfl,head_op,on,if_true]
    simp [edit,idle,Move.int,Move.code,WordSimulation.MultiTape.displacement,Move.nat,emit,relabel,Data.atPC,f]
  have active (z : State r body.phases) (h : body.code.fetch z.pc (snapshot x z)≠.stop) :
      tick c x A (relabel f z)=relabel f (tick body.code x A z) := by
    apply map_tick
    change (looping guard body.code).fetch (Fin.natAdd 1 z.pc) _=_
    rw [sub_op]
    cases op : body.code.fetch z.pc (snapshot x z) <;> simp_all [f]
  have transfer (z : State r body.phases) (h : body.code.fetch z.pc (snapshot x z)=.stop) :
      tick c x A (relabel f z)=enter (top body.phases) z := by
    simp only [tick,show (relabel f z).pc=Fin.natAdd 1 z.pc from rfl,
      show snapshot x (relabel f z)=snapshot x z from rfl,show c=looping guard body.code from rfl,sub_op,h]
    simp [edit,idle,Move.int,Move.code,WordSimulation.MultiTape.displacement,Move.nat,emit,relabel,enter]
  obtain ⟨v,le,h⟩ := returns f (top body.phases) x A active transfer (s.atPC body.code.first) m
    (by simp only [execute];exact stopped)
  rw [execute] at h
  refine ⟨1+v,by omega,?_⟩
  rw [add_steps]
  simp only [steps]
  change steps c x A (tick c x A (s.atPC (top body.phases))) v=_
  rw [first]
  exact h

theorem rounds (guard : Snap r→Bool) (body : Piece r) (x : ReductionLanguages.Input) (A : Word→Bool)
    (n C : ℕ) (d : ℕ→Data r) (enabled : ∀j,j<n→guardAt guard x (d j)=true)
    (done : guardAt guard x (d n)=false) (bodyRun : ∀j,j<n→Runs body x A (d j) (d (j+1)) C) :
    Runs (loopPiece guard body) x A (d 0) (d n) (n*(C+2)) := by
  have reached (m : ℕ) (le : m≤n) : ∃t≤m*(C+2),
      steps (looping guard body.code) x A ((d 0).atPC (top body.phases)) t=(d m).atPC (top body.phases) := by
    induction m with
    | zero => exact ⟨0,by simp,rfl⟩
    | succ m ih =>
      obtain ⟨u,ub,at_⟩ := ih (by omega)
      obtain ⟨v,vb,next⟩ := one_round _ _ _ _ _ _ _ (enabled m (by omega)) (bodyRun m (by omega))
      exact ⟨u+v,by rw [Nat.succ_mul];omega,by rw [add_steps,at_,next]⟩
  obtain ⟨t,le,path⟩ := reached n le_rfl
  refine ⟨top body.phases,t,le,path,?_⟩
  change (looping guard body.code).fetch (top body.phases) _=_
  rw [head_op,if_neg]
  simpa only [Bool.not_eq_true] using done

end Paper7.CircuitLanguages.Preparation.Control
#print axioms Paper7.CircuitLanguages.Preparation.Control.rounds
