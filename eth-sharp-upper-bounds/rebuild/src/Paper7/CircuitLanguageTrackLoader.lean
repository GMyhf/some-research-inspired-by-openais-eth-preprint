import Paper7.CircuitLanguageTrackLoaderMedia

/-! The physical converter marks the origin, copies and erases each raw
input cell, and rewinds the same two heads. All unused tapes stay blank. -/
namespace Paper7.CircuitLanguages.Preparation.TrackLoad
open WordSimulation WordSimulation.MultiTape ReductionLanguages

inductive Mode where | mark | scan | back | done
def glyph : Mode→Fin 2→Bool | .mark=>![false,false] | .scan=>![true,false] | .back=>![false,true] | .done=>![true,true]
def decode (v : Fin 2→Bool) : Mode:=if v 0 then (if v 1 then .done else .scan) else (if v 1 then .back else .mark)
theorem roundtrip (m : Mode) : decode (glyph m)=m:=by cases m <;> rfl

def group (src dst : Fin k) (a b c : α) (i : Fin k):=if i=src then a else if i=dst then b else c
def state (src dst : Fin k) (mode : Mode) (x : Input) (j : ℕ) (mark : Bool) (pos : ℕ):Config 2 k 8:=
  ⟨glyph mode,group src dst (pos:ℤ) (pos:ℤ) 0,group src dst (source x j mark) (buffer x j) (fun _ _=>false)⟩
abbrev Probe (k : ℕ):=Query 2 k 8→Bool
def headCell (v : Probe k) (i : Fin k) (h : Fin 8):=v (.inr (i,h))
def act (src dst : Fin k) (v : Probe k) (m : Mode) (l r : Letter) (dir : Fin 3) :Action 2 k 8:=
  ⟨glyph m,fun i=>group src dst l r (headCell v i) i,group src dst dir dir 1⟩
def command (src dst : Fin k) (v : Probe k):Option (Action 2 k 8):=
  let l:=headCell v src
  let r:=headCell v dst
  match decode (v ∘ Sum.inl) with
  | .mark=>some (act src dst v .scan (flag l true) r 1)
  | .scan=>if l 1 then some (act src dst v .scan (unaryWord l) (bitWord (l 0)) 2)
    else some (act src dst v .back l r 1)
  | .back=>if l 2 then some (act src dst v .done (flag l false) r 1)
    else some (act src dst v .back l r 0)
  | .done=>none
def machine (src dst : Fin k):Machine 2 k 8:=⟨Vector.ofFn (fun i=>command src dst (decodeKey i))⟩
theorem fetched (src dst : Fin k) (C : Config 2 k 8) :
    (machine src dst).table[code (read C)]=command src dst (read C):=by
  change (Vector.ofFn _)[(code (read C)).val]=_;rw [Vector.getElem_ofFn,decode_code]
theorem apply_hit (src dst : Fin k) (C : Config 2 k 8) (a : Action 2 k 8) (hit : command src dst (read C)=some a) :
    step (machine src dst) C=applyAction a C:=by unfold MultiTape.step result;rw [fetched,hit];rfl

theorem at_left (s d : Fin k) (m : Mode) (x : Input) (j : ℕ) (a : Bool) (p : ℕ) :
    headCell (read (state s d m x j a p)) s=source x j a p:=by funext h;simp [headCell,MultiTape.read,state,group]
theorem at_right (s d : Fin k) (diff : d≠s) (m : Mode) (x : Input) (j : ℕ) (a : Bool) (p : ℕ) :
    headCell (read (state s d m x j a p)) d=buffer x j p:=by funext h;simp [headCell,MultiTape.read,state,group,diff]
theorem mode_value (s d : Fin k) (m : Mode) (x : Input) (j : ℕ) (a : Bool) (p : ℕ) :
    decode (read (state s d m x j a p) ∘ Sum.inl)=m:=roundtrip m

theorem frame (s d : Fin k) (diff : d≠s) (m m' : Mode) (x : Input) (j j' : ℕ) (a a' : Bool) (p p' : ℕ)
    (l r : Letter) (dir : Fin 3) (moves : (p:ℤ)+displacement dir=p')
    (left_ : ∀z h,(if z=(p:ℤ) then l h else source x j a z h)=source x j' a' z h)
    (right_ : ∀z h,(if z=(p:ℤ) then r h else buffer x j z h)=buffer x j' z h) :
    applyAction (act s d (read (state s d m x j a p)) m' l r dir) (state s d m x j a p)=state s d m' x j' a' p':=by
  apply Config.mk.injEq .. |>.mpr;refine ⟨rfl,?_,?_⟩
  · funext i;by_cases sl:i=s
    · simpa [sl,applyAction,act,state,group] using moves
    · by_cases dr:i=d
      · simpa [dr,applyAction,act,state,group,diff] using moves
      · simp [act,state,group,sl,dr,displacement]
  · funext i z h;by_cases sl:i=s
    · simpa [sl,applyAction,act,state,group] using left_ z h
    · by_cases dr:i=d
      · simpa [dr,applyAction,act,state,group,diff] using right_ z h
      · simp [act,state,group,sl,dr,headCell,MultiTape.read]

theorem unchanged (t : ℤ→Letter) (p z : ℤ) (h : Fin 8) :
    (if z=p then t p h else t z h)=t z h:=by by_cases pos:z=p <;> simp [pos]

theorem marking (s d : Fin k) (diff : d≠s) (x : Input) :
    step (machine s d) (state s d .mark x 0 false 0)=state s d .scan x 0 true 0:=by
  unfold MultiTape.step result;rw [fetched];simp only [command,mode_value,at_left,at_right _ _ diff,Option.getD_some]
  exact frame s d diff _ _ x 0 0 false true 0 0 _ _ 1 rfl (fun z h=>toggle _ _ _ _ z h) (fun z h=>unchanged _ _ z h)
theorem scanning (s d : Fin k) (diff : d≠s) (x : Input) (j : ℕ) (inside : j<x.1) :
    step (machine s d) (state s d .scan x j true j)=state s d .scan x (j+1) true (j+1):=by
  unfold MultiTape.step result;rw [fetched];simp only [command,mode_value,at_left,at_presence,decide_eq_true inside,if_true,at_data,Option.getD_some]
  exact frame s d diff _ _ x j (j+1) true true j (j+1) _ _ 2 (by rfl) (fun z h=>write_source _ _ z h) (fun z h=>write_buffer _ _ z h)
theorem turnaround (s d : Fin k) (diff : d≠s) (x : Input) :
    step (machine s d) (state s d .scan x x.1 true x.1)=state s d .back x x.1 true x.1:=by
  unfold MultiTape.step result;rw [fetched];simp only [command,mode_value,at_left,at_right _ _ diff,at_presence,lt_self_iff_false,decide_false,Bool.false_eq_true,if_false,Option.getD_some]
  exact frame s d diff _ _ x _ _ true true _ _ _ _ 1 (by simp [displacement]) (fun z h=>unchanged _ _ z h) (fun z h=>unchanged _ _ z h)
theorem retreating (s d : Fin k) (diff : d≠s) (x : Input) (j : ℕ) :
    step (machine s d) (state s d .back x x.1 true (j+1))=state s d .back x x.1 true j:=by
  unfold MultiTape.step result;rw [fetched];simp only [command,mode_value,at_left,at_right _ _ diff,at_origin,Nat.succ_ne_zero,decide_false,Bool.false_eq_true,if_false,Option.getD_some]
  exact frame s d diff _ _ x _ _ true true _ _ _ _ 0 (by change ((j+1:ℕ):ℤ)+(-1)=(j:ℤ);omega) (fun z h=>unchanged _ _ z h) (fun z h=>unchanged _ _ z h)
theorem cleared (s d : Fin k) (diff : d≠s) (x : Input) :
    step (machine s d) (state s d .back x x.1 true 0)=state s d .done x x.1 false 0:=by
  unfold MultiTape.step result;rw [fetched];simp only [command,mode_value,at_left,at_right _ _ diff,at_origin,decide_true,if_true,Option.getD_some]
  exact frame s d diff _ _ x _ _ true false 0 0 _ _ 1 rfl (fun z h=>toggle _ _ _ _ z h) (fun z h=>unchanged _ _ z h)
theorem finished (s d : Fin k) (x : Input) : (machine s d).table[code (read (state s d .done x x.1 false 0))]=none:=by
  rw [fetched];simp only [command,mode_value]

theorem copies (s d : Fin k) (diff : d≠s) (x : Input) (j : ℕ) (bounded : j≤x.1) :
    run (machine s d) (state s d .scan x 0 true 0) j=state s d .scan x j true j:=by
  induction j with
  | zero=>rfl
  | succ j ih=>rw [run,ih (by omega),scanning s d diff x j (by omega)]
theorem rewinds (s d : Fin k) (diff : d≠s) (x : Input) (j : ℕ) :
    run (machine s d) (state s d .back x x.1 true j) j=state s d .back x x.1 true 0:=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    rw [show j+1=1+j by omega,ReductionLanguages.run_add]
    change run _ (step _ (state s d .back x x.1 true (1+j))) j=_
    rw [show 1+j=j+1 by omega,retreating s d diff x,ih]
theorem full (s d : Fin k) (diff : d≠s) (x : Input) :
    run (machine s d) (state s d .mark x 0 false 0) (2*x.1+3)=state s d .done x x.1 false 0:=by
  rw [show 2*x.1+3=((1+x.1)+1)+x.1+1 by omega,ReductionLanguages.run_add,ReductionLanguages.run_add,
    ReductionLanguages.run_add,ReductionLanguages.run_add]
  change MultiTape.step _ (run _ (MultiTape.step _ (run _ (MultiTape.step _ (state s d .mark x 0 false 0)) x.1)) x.1)=_
  rw [marking s d diff,copies s d diff _ _ le_rfl,turnaround s d diff,rewinds s d diff,cleared s d diff]

end Paper7.CircuitLanguages.Preparation.TrackLoad
#print axioms Paper7.CircuitLanguages.Preparation.TrackLoad.full


