import Paper7.NativeDfsAnchorStamp

/-! Once all heads are home, erase each temporary origin marker in
one simultaneous physical write. Every reusable work tape then has
its original all-blank contents and its exact initial head position. -/
namespace Paper7.NativeDfsControl.Anchor
open WordSimulation.MultiTape
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

def eraseAction (v:Query 1 k (B+1)→Bool):Action 1 k (B+1):=
  ⟨fun _=>true,fun i b=>if b=Fin.last B then false else v (.inr (i,b)),fun _=>1⟩
def eraser (k B:ℕ):Machine 1 k (B+1):=⟨Vector.ofFn (fun h=>let v:=decodeKey h
  if v (.inl 0) then none else some (eraseAction v))⟩
theorem erase_table (C:Config 1 k (B+1)):
    (eraser k B).table[code (read C)]=(if C.register 0 then none else some (eraseAction (read C))):=by
  change (Vector.ofFn _)[(code (read C)).val]=_;rw [Vector.getElem_ofFn,decode_code];rfl

def releasedTape (tape:Fin k→ℤ→Fin (B+1)→Bool) (i:Fin k) (z:ℤ) (h:Fin (B+1)):Bool:=
  if h=Fin.last B then false else tape i z h
def releasedState (C:Config q k (B+1)):Config 1 k (B+1):=⟨fun _=>true,fun _=>0,releasedTape C.tape⟩

theorem erased (C:Config q k (B+1)) (zero:C.head=fun _=>0) (marks:Anchored (Fin.last B) C):
    run (eraser k B) (Sequential.transfer (fun _:Fin 1=>false) C) 1=releasedState C:=by
  change step (eraser k B) _=_
  unfold step result;rw [erase_table];change applyAction (eraseAction (read _)) _=_
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i;change C.head i+0=0;rw [zero];rfl
  · funext i z h
    change (if z=C.head i then (if h=Fin.last B then false else C.tape i (C.head i) h) else C.tape i z h)=releasedTape C.tape i z h
    rw [zero];unfold releasedTape
    by_cases at_:z=0
    · subst z;rfl
    · rw [if_neg at_]
      by_cases high:h=Fin.last B
      · subst h;rw [if_pos rfl,marks,decide_eq_false at_]
      · rw [if_neg high]

def release (M:Machine q k (B+1)):=Sequential.machine M (eraser k B) (fun _:Fin 1=>false)
def opening (C:Config q k (B+1)):=Sequential.leftState (fun _:Fin 1=>false) C

theorem left_clean (M:Machine q k (B+1)) (C:Config q k (B+1)) (t W:ℕ)
    (stop_:M.table[code (read (run M C t))]=none) (space:Contained M C t W)
    (zero:(run M C t).head=fun _=>0) (marks:Anchored (Fin.last B) (run M C t)):
    ∃v≤t+2,let S:=run (release M) (opening C) v
      (release M).table[code (read S)]=none ∧ S.head=(fun _=>0) ∧
      S.tape=releasedTape (run M C t).tape ∧ Contained (release M) (opening C) v W:=by
  let T:=run M C t;let R:=eraser k B;let b:Fin 1→Bool:=fun _=>false
  have pass:=erased T zero marks
  have within:Contained R (Sequential.transfer b T) 1 0:=by
    intro j hj i;rcases (show j=0 ∨ j=1 by omega) with z|z <;>subst j
    · change -(0:ℤ)≤T.head i ∧ T.head i≤(0:ℤ);rw [zero];exact ⟨le_rfl,le_rfl⟩
    · rw [show run R (Sequential.transfer b T) 1=releasedState T from pass];change -(0:ℤ)≤0 ∧ (0:ℤ)≤0;omega
  obtain ⟨v,lim,span,path⟩:=sequential_space M R b b C t 1 W 0 space stop_ within
  rw [show run R (Sequential.transfer b (run M C t)) 1=releasedState T from pass] at path
  refine ⟨v,by omega,?_,?_,?_,?_⟩
  · rw [show run (release M) (opening C) v=_ from path,release,Sequential.right_stopped,erase_table];rfl
  · rw [show run (release M) (opening C) v=_ from path];rfl
  · rw [show run (release M) (opening C) v=_ from path];rfl
  · simpa only [Nat.max_zero] using span
end Paper7.NativeDfsControl.Anchor
#print axioms Paper7.NativeDfsControl.Anchor.left_clean
