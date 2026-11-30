import Paper7.DegreeThreeCycleContract
import Paper7.DegreeThreeTour
import Mathlib.Tactic.FinCases

/-! One crossbar of figure 8. Its old required edge is replaced with
an entry edge, a parallel upper/lower pair, and an exit edge. The two
new named vertices force a traversal of the original edge. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Diamond
open Equiv Equiv.Perm
open scoped Classical
variable {V E:Type}
abbrev Kept (a:E):={e:E//e≠a}
abbrev Edges (a:E):=Kept a⊕Fin 4
def src (G:Graph V E) (a:E):Fin 4→V⊕Fin 2:=![.inl (G.src a),.inr 0,.inr 0,.inr 1]
def dst (G:Graph V E) (a:E):Fin 4→V⊕Fin 2:=![.inr 0,.inr 1,.inr 1,.inl (G.dst a)]
def graph (G:Graph V E) (a:E):Graph (V⊕Fin 2) (Edges a) where
  src:=Sum.elim (fun e=>.inl (G.src e.val)) (src G a)
  dst:=Sum.elim (fun e=>.inl (G.dst e.val)) (dst G a)
def encode (a e:E):Edges a:=if h:e=a then .inr 0 else .inl ⟨e,h⟩
def decode (a:E):Edges a→E:=Sum.elim Subtype.val (fun _=>a)
def arc (up:Bool):Fin 4:=if up then 1 else 2
def internal (up:Bool) (i:Fin 2):Fin 4:=if i=0 then arc up else 3
def edges (a:E) (up:Bool) (p:V→E):(V⊕Fin 2)→Edges a:=
  Sum.elim (fun x=>encode a (p x)) (fun i=>.inr (internal up i))
theorem decode_encode (a e:E):decode a (encode a e)=e:=by
  unfold encode;split_ifs with h
  · exact h.symm
  · rfl
theorem old_ends (G:Graph V E) (a e:E):
    (graph G a).src (encode a e)=.inl (G.src e) ∧
      (graph G a).dst (encode a e)=if e=a then .inr 0 else .inl (G.dst e):=by
  unfold encode;split_ifs with h
  · subst e;exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
variable [Fintype V] [DecidableEq V]
def extend (G:Graph V E) (a:E) (t:G.Tour) (use_:t.Uses a) (up:Bool):(graph G a).Tour where
  next:=CycleSplice.added (k:=1) t.next (G.src a)
  edge:=edges a up t.edge
  source x:=by
    rcases x with x|i
    · exact (old_ends G a _).1.trans (congrArg Sum.inl (t.source x))
    · fin_cases i <;>cases up <;>rfl
  target x:=by
    rcases x with x|i
    · change (graph G a).dst (encode a (t.edge x))=_
      rw [(old_ends G a _).2,CycleSplice.old]
      by_cases h:x=G.src a
      · subst x;change t.edge (G.src a)=a at use_
        rw [if_pos use_,if_pos rfl]
      · have ne:t.edge x≠a:=fun eq=>h ((t.uses_iff x a).mp eq).1.symm
        rw [if_neg h,if_neg ne,t.target]
    · fin_cases i
      · trans Sum.inr (1:Fin 2)
        · cases up <;>rfl
        · exact (CycleSplice.at_next t.next (G.src a) (0:Fin 1)).symm
      · trans Sum.inl (t.next (G.src a))
        · change Sum.inl (G.dst a)=Sum.inl (t.next (G.src a))
          rw [t.used_target a use_]
        · exact (CycleSplice.at_last (k:=1) t.next (G.src a)).symm
  spanning:=CycleSplice.spans t.next (G.src a) t.spanning

theorem residual (G:Graph V E) (a:E) (t:G.Tour) (use_:t.Uses a) (up:Bool) (e:Kept a):
    (extend G a t use_ up).Uses (.inl e) ↔ t.Uses e.val:=by
  change encode a (t.edge (G.src e.val))=.inl e ↔ t.edge (G.src e.val)=e.val
  constructor
  · intro h;simpa only [decode_encode] using congrArg (decode a) h
  · intro h;rw [h];simp [encode,e.property]
theorem upper (G:Graph V E) (a:E) (t:G.Tour) (use_:t.Uses a) (up:Bool):
    (extend G a t use_ up).Uses (.inr 1) ↔ up=true:=by
  change Sum.inr (α:=Kept a) (arc up)=Sum.inr (1:Fin 4) ↔ _
  rw [Sum.inr.injEq];cases up <;>decide
theorem lower (G:Graph V E) (a:E) (t:G.Tour) (use_:t.Uses a) (up:Bool):
    (extend G a t use_ up).Uses (.inr 2) ↔ up=false:=by
  change Sum.inr (α:=Kept a) (arc up)=Sum.inr (2:Fin 4) ↔ _
  rw [Sum.inr.injEq];cases up <;>decide
end Paper7.DegreeThreeHamiltonian.PlaneCross.Diamond
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Diamond.extend
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Diamond.residual
