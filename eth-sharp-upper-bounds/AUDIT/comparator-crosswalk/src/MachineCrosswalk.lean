import VisitedTrimFixture24
import Paper7.WordMultiTapeMachine

/-! Finite serial simulation on the actual primitive transition/located configuration
definitions supplied by the pinned comparator interface. No transition is an oracle:
source delta and the finite indexing are parameters fixed before the input.
The source already-loaded-to-target I/O installation is separate. -/
namespace SharpETH.Crosswalk.Machine
open OAI.Algorithms.SubexponentialSAT Computation SqrtLogSpace
open Turing
noncomputable section
abbrev Buf (h : ℕ) := Fin h → Bool
abbrev Act (q h : ℕ) := Buf q × Buf h × (Fin h → Fin 3)
abbrev Ctrl (q h : ℕ) := ((Fin (h+1) × Buf q × Buf h) ⊕ ((Fin (h+1) × Bool) × Act q h))
abbrev Tapes (h : ℕ) := Fin h → Tape (Option Bool)
abbrev Positions (h : ℕ) := Fin h → ℤ
abbrev Symbol := Option Bool
abbrev PA := Turing.TM0.Stmt Symbol
structure Spec (q h : ℕ) where
  seed : Fin h
  start : Buf q
  delta : Buf q → Buf h → Option (Act q h)

variable {q h : ℕ}
def maxIx (h : ℕ) : Fin (h+1) := ⟨h,by omega⟩
def succIx (z : Fin (h+1)) (hz : z.val<h) : Fin (h+1) := ⟨z.val+1,by omega⟩
def bank (z : Fin (h+1)) (hz : z.val<h) : Fin h := ⟨z.val,hz⟩
def rd (z : Fin (h+1)) (r : Buf q) (b : Buf h) : Ctrl q h := .inl (z,r,b)
def wr (z : Fin (h+1)) (b : Bool) (a : Act q h) : Ctrl q h := .inr ((z,b),a)
def boundary (r : Buf q) : Ctrl q h := rd 0 r (fun _=>false)
def which (d : Spec q h) : Ctrl q h → Fin h
  | .inl (z,_,_) | .inr ((z,_),_) => if hz:z.val<h then bank z hz else d.seed
def moveStmt (d : Fin 3) (c : Symbol) : PA :=
  if d=0 then .move .left else if d=1 then .write c else .move .right
def tick (d : Spec q h) (s : Ctrl q h) (v : Symbol) : Bool ⊕ (Ctrl q h × PA) :=
  match s with
  | .inl (z,r,b) =>
    if hz:z.val<h then .inr (rd (succIx z hz) r (Function.update b (bank z hz) (v.getD false)),.write v)
    else match d.delta r b with
         | none => .inl true
         | some a => .inr (wr 0 false a,.write v)
  | .inr ((z,f),a) =>
    if hz:z.val<h then
      if f then .inr (wr (succIx z hz) false a, moveStmt (a.2.2 (bank z hz)) v)
      else .inr (wr z true a,.write (some (a.2.1 (bank z hz))))
    else .inr (boundary a.1,.write v)

def enc (q h : ℕ) := Fintype.equivFin (Ctrl q h)
def machine (d : Spec q h) : PrimitiveMachine where
  tapeCount := h
  stateCount := Fintype.card (Ctrl q h)
  inputTape := d.seed
  start := enc q h (boundary d.start)
  scan j := which d ((enc q h).symm j)
  transition j v := (tick d ((enc q h).symm j) v).map id (fun z=> (enc q h z.1,z.2))

def actionTape (a : PA) (t : Tape Symbol) : Tape Symbol :=
  match a with
  | .move d => t.move d
  | .write b => t.write b

def At (d : Spec q h) (s : Ctrl q h) (T : Tapes h) (P : Positions h)
    (c : LocatedCfg (machine d)) : Prop :=
  c.config.state=.inr (enc q h s) ∧ c.config.tapes=T ∧ c.position=P

theorem micro (d : Spec q h) {s v : Ctrl q h} {T : Tapes h} {P : Positions h}
    {c : LocatedCfg (machine d)} (at_ : At d s T P c) (a : PA)
    (go : tick d s (T (which d s)).head=.inr (v,a)) :
    ∃ e, locatedStep (machine d) c=some e ∧
      At d v (Function.update T (which d s) (actionTape a (T (which d s))))
        (Function.update P (which d s) (P (which d s)+headDisplacement a)) e := by
  rcases at_ with ⟨hs,ht,hp⟩
  have scan : (machine d).scan (enc q h s) = which d s := by simp [machine]
  have act : (machine d).transition (enc q h s)
      ((c.config.tapes ((machine d).scan (enc q h s))).head) = .inr (enc q h v,a) := by
    simp only [ht,machine,Equiv.symm_apply_apply,go,Sum.map_inr]
  let next : (machine d).Cfg := ⟨.inr (enc q h v), Function.update T (which d s) (actionTape a (T (which d s)))⟩
  have step : (machine d).step c.config=some next := by
    simp only [PrimitiveMachine.step,hs]
    rw [act,scan,ht]
    cases a <;> rfl
  have ld : locatedStep (machine d) c = some (c.monitor next) := by
    unfold locatedStep
    rw [step]; rfl
  refine ⟨_,ld,?_,?_,?_⟩
  · simp [LocatedCfg.monitor,hs,act,next]
  · simp [LocatedCfg.monitor,hs,act,next]
  · simpa only [scan,hp] using locatedStep_position_action ld hs act

theorem noop (d : Spec q h) {s v : Ctrl q h} {T : Tapes h} {P : Positions h}
    {c : LocatedCfg (machine d)} (at_ : At d s T P c)
    (go : tick d s (T (which d s)).head=.inr (v,.write (T (which d s)).head)) :
    ∃ e, locatedStep (machine d) c=some e ∧ At d v T P e := by
  simpa [actionTape,Tape.write_self,headDisplacement,Function.update_eq_self] using micro d at_ _ go

def heads (T : Tapes h) : Buf h := fun i => (T i).head.getD false
def seen (T : Tapes h) (z : ℕ) : Buf h := fun i => if i.val<z then heads T i else false
theorem nextSeen (T : Tapes h) (z : Fin (h+1)) (hz:z.val<h) :
    Function.update (seen T z.val) (bank z hz) (heads T (bank z hz)) = seen T (z.val+1) := by
  funext i
  by_cases hi:i=bank z hz
  · subst i
    simp [seen,bank]
  · have hne : i.val≠z.val := fun hv => hi (Fin.ext hv)
    rw [Function.update_of_ne hi]
    unfold seen
    by_cases hx:i.val<z.val <;> simp [hx,show (i.val<z.val+1)↔(i.val<z.val) by omega]
theorem readSweep (d : Spec q h) (r : Buf q) (T : Tapes h) (P : Positions h)
    (z : Fin (h+1)) (c : LocatedCfg (machine d)) (at_: At d (rd z r (seen T z.val)) T P c) :
    ∃ e, Trace (locatedStep (machine d)) (h-z.val) c e ∧ At d (rd (maxIx h) r (heads T)) T P e := by
  if hz:z.val<h then
    have hb : which d (rd z r (seen T z.val))=bank z hz := by simp [which,rd,hz]
    have go : tick d (rd z r (seen T z.val)) (T (which d (rd z r (seen T z.val)))).head =
        .inr (rd (succIx z hz) r (seen T (z.val+1)), .write (T (which d (rd z r (seen T z.val)))).head) := by
      rw [hb]
      simpa only [rd,tick,dif_pos hz,heads] using congrArg
        (fun x : Buf h => (Sum.inr (rd (succIx z hz) r x, .write (T (bank z hz)).head) : Bool ⊕ (Ctrl q h × PA)))
        (nextSeen T z hz)
    obtain ⟨e,hs,he⟩ := noop d at_ go
    obtain ⟨f,hf,ha⟩ := readSweep d r T P (succIx z hz) e he
    exact ⟨f, by rw [show h-z.val=(h-(succIx z hz).val)+1 by simp [succIx];omega]; exact .cons hs hf,ha⟩
  else
    have he : z=maxIx h := Fin.ext (by have:=z.isLt; simp [maxIx];omega)
    subst z
    refine ⟨c,by simpa [maxIx] using Trace.refl (step:=locatedStep (machine d)) c,?_⟩
    have eqSeen : seen T h = heads T := by funext i;simp [seen, i.isLt]
    simpa only [maxIx,eqSeen] using at_
termination_by h-z.val
decreasing_by simp only [succIx];omega
def merged {α : Type*} (z : ℕ) (F G : Fin h→α) : Fin h→α := fun j=> if j.val<z then G j else F j

theorem merged_write {α : Type*} (z : Fin (h+1)) (hz:z.val<h) (F G : Fin h→α) :
    Function.update (merged z.val F G) (bank z hz) (G (bank z hz)) = merged (z.val+1) F G := by
  funext j
  by_cases hj:j=bank z hz
  · subst j; simp [merged,bank]
  · have ne:j.val≠z.val := fun hv=>hj (Fin.ext hv)
    have hh : (j.val<z.val+1) ↔ (j.val<z.val) := by omega
    simp only [Function.update_of_ne hj,merged,hh]

def shifted (u : Fin 3) (x : Tape Symbol) : Tape Symbol :=
  if u=0 then x.move .left else if u=1 then x else x.move .right
def tapesAfter (a : Act q h) (T : Tapes h) : Tapes h := fun j=>
  shifted (a.2.2 j) ((T j).write (some (a.2.1 j)))
def posAfter (a : Act q h) (P : Positions h) : Positions h := fun j=>
  P j + Paper7.WordSimulation.MultiTape.displacement (a.2.2 j)

theorem action_move (u : Fin 3) (x : Tape Symbol) :
    actionTape (moveStmt u x.head) x = shifted u x := by
  by_cases h0:u=0 <;> by_cases h1:u=1 <;> simp [moveStmt,shifted,h0,h1,actionTape,Tape.write_self]
theorem disp_move (u : Fin 3) (v : Symbol) :
    headDisplacement (moveStmt u v) = Paper7.WordSimulation.MultiTape.displacement u := by
  by_cases h0:u=0 <;> by_cases h1:u=1 <;> simp [moveStmt,headDisplacement,Paper7.WordSimulation.MultiTape.displacement,h0,h1]

theorem writeMove (d : Spec q h) (a : Act q h) (T : Tapes h) (P : Positions h)
    (z : Fin (h+1)) (hz:z.val<h) (c : LocatedCfg (machine d))
    (at_: At d (wr z false a) (merged z.val T (tapesAfter a T)) (merged z.val P (posAfter a P)) c) :
    ∃ e, Trace (locatedStep (machine d)) 2 c e ∧
      At d (wr (succIx z hz) false a) (merged (z.val+1) T (tapesAfter a T)) (merged (z.val+1) P (posAfter a P)) e := by
  let i:=bank z hz
  let TT:=merged z.val T (tapesAfter a T)
  let PP:=merged z.val P (posAfter a P)
  have wi : ∀f,which d (wr z f a)=i := fun f=>by simp [which,wr,hz,i]
  have ti : TT i = T i := by simp [TT,merged,i,bank]
  have pi : PP i = P i := by simp [PP,merged,i,bank]
  let written := (T i).write (some (a.2.1 i))
  let U:=Function.update TT i written
  have go : tick d (wr z false a) (TT (which d (wr z false a))).head =
      .inr (wr z true a,.write (some (a.2.1 i))) := by simp [tick,wr,hz,i]
  obtain ⟨e,he,ea⟩ := micro d at_ _ go
  have ae : At d (wr z true a) U PP e := by
    have eqT : merged z.val T (tapesAfter a T) i = T i := ti
    simp only [wi,eqT,actionTape,headDisplacement,add_zero] at ea
    change At d (wr z true a) U (Function.update PP i (PP i)) e at ea
    rw [Function.update_eq_self] at ea
    exact ea
  have go2 : tick d (wr z true a) (U (which d (wr z true a))).head =
      .inr (wr (succIx z hz) false a,moveStmt (a.2.2 i) (U i).head) := by simp [tick,wr,hz,i,which]
  obtain ⟨f,hf,fa⟩:=micro d ae _ go2
  have tf : Function.update U i (shifted (a.2.2 i) (U i)) = merged (z.val+1) T (tapesAfter a T) := by
    have hh:=merged_write z hz T (tapesAfter a T)
    simpa only [U,Function.update_self,Function.update_idem,tapesAfter] using hh
  have pf : Function.update PP i (PP i + Paper7.WordSimulation.MultiTape.displacement (a.2.2 i)) = merged (z.val+1) P (posAfter a P) := by
    rw [pi]; exact merged_write z hz P (posAfter a P)
  exact ⟨f,.cons he (.cons hf (.refl _)),by simpa only [wi,action_move,disp_move,tf,pf] using fa⟩

theorem writeSweep (d : Spec q h) (a : Act q h) (T : Tapes h) (P : Positions h)
    (z : Fin (h+1)) (c : LocatedCfg (machine d))
    (at_:At d (wr z false a) (merged z.val T (tapesAfter a T)) (merged z.val P (posAfter a P)) c) :
    ∃ e, Trace (locatedStep (machine d)) (2*(h-z.val)+1) c e ∧
      At d (boundary a.1) (tapesAfter a T) (posAfter a P) e := by
  if hz:z.val<h then
    obtain ⟨e,he,ea⟩:=writeMove d a T P z hz c at_
    obtain ⟨f,hf,fa⟩:=writeSweep d a T P (succIx z hz) e ea
    exact ⟨f,by convert he.trans hf using 1; simp only [succIx]; omega,fa⟩
  else
    have he : z=maxIx h := Fin.ext (by have:=z.isLt; simp [maxIx];omega)
    subst z
    have mlast {α : Type} (X Y : Fin h→α) : merged h X Y=Y := by
      funext j;simp [merged,j.isLt]
    have ea : At d (wr (maxIx h) false a) (tapesAfter a T) (posAfter a P) c := by
      change At d (wr (maxIx h) false a) (merged h T (tapesAfter a T)) (merged h P (posAfter a P)) c at at_
      rw [mlast T _,mlast P _] at at_
      exact at_
    obtain ⟨e,ee,ea'⟩ := noop d ea (v:=boundary a.1) (by simp [tick,wr,maxIx])
    exact ⟨e,by simpa [maxIx] using (Trace.cons ee (.refl _)),ea'⟩
termination_by h-z.val
decreasing_by simp only [succIx];omega

theorem macro_exact (d : Spec q h) (r : Buf q) (T : Tapes h) (P : Positions h)
    (c : LocatedCfg (machine d)) (at_:At d (boundary r) T P c)
    (a : Act q h) (live:d.delta r (heads T)=some a) :
    ∃ e,Trace (locatedStep (machine d)) (3*h+2) c e ∧
      At d (boundary a.1) (tapesAfter a T) (posAfter a P) e := by
  have s0 : seen T 0 = (fun _=>false) := by funext j;simp [seen]
  obtain ⟨e,he,ea⟩:=readSweep d r T P 0 c (by simpa only [Fin.val_zero,s0,boundary] using at_)
  obtain ⟨f,hf,fa⟩:=noop d ea (v:=wr 0 false a) (by simp [tick,rd,maxIx,live])
  have m0 {α : Type} (F G:Fin h→ α) : merged 0 F G=F := by funext j;simp [merged]
  obtain ⟨g,hg,ga⟩:=writeSweep d a T P 0 f (by simpa only [Fin.val_zero,m0] using fa)
  refine ⟨g,?_,ga⟩
  convert he.trans (Trace.cons hf hg) using 1; simp; omega

/-- Stop before performing a terminal action, once all source read registers
are present. This is the splice point for an output phase. -/
theorem dispatch (d : Spec q h) (r : Buf q) (T : Tapes h) (P : Positions h)
    (c : LocatedCfg (machine d)) (at_:At d (boundary r) T P c) :
    ∃e,Trace (locatedStep (machine d)) h c e ∧ At d (rd (maxIx h) r (heads T)) T P e := by
  have s0 : seen T 0 = (fun _=>false) := by funext j;simp [seen]
  simpa only [Fin.val_zero,Nat.sub_zero] using readSweep d r T P 0 c
    (by simpa only [Fin.val_zero,s0,boundary] using at_)
end
end SharpETH.Crosswalk.Machine
#print axioms SharpETH.Crosswalk.Machine.macro_exact
#print axioms SharpETH.Crosswalk.Machine.dispatch
