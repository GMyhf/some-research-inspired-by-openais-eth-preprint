import Paper7.DegreeThreePlaneTap
import Paper7.DegreeThreeCrossDiamondEquiv
import Paper7.DegreeThreeCrossRungs

/-! Keep the physically appropriate side of every tapped or split arc.
The choice may vary from edge to edge. The returned names are injective
and preserve used/unused values for the actual spanning-tour bijections. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Tails
open scoped Classical
variable {V E:Type}
def ap (b:Bool):Fin 14:=if b then 1 else 0
def bp (b:Bool):Fin 14:=if b then 3 else 2
def step (a b:E) (side:E→Bool) (e:E):XorGraph.Edges a b:=
  if ha:e=a then .inr (ap (side e)) else if hb:e=b then .inr (bp (side e)) else .inl ⟨e,ha,hb⟩
def unstep (a b:E):XorGraph.Edges a b→E:=Sum.elim Subtype.val (fun j=>if j=2 ∨ j=3 then b else a)
theorem inverse (a b:E) (side:E→Bool) (e:E):unstep a b (step a b side e)=e:=by
  unfold step;split_ifs with a_ b_
  · subst e;cases side a <;>rfl
  · subst e;cases side b <;>rfl
  · rfl
def stepEmb (a b:E) (side:E→Bool):E↪XorGraph.Edges a b:=⟨step a b side,by
  intro x y eq;simpa only [inverse] using congrArg (unstep a b) eq⟩
theorem separated (a b:E) (side:E→Bool) (e:E) (i:Fin 4):step a b side e≠.inr (rung i):=by
  have A:∀b i,ap b≠rung i:=by decide
  have B:∀b i,bp b≠rung i:=by decide
  unfold step;split_ifs
  · exact fun eq=>A _ i (Sum.inr.inj eq)
  · exact fun eq=>B _ i (Sum.inr.inj eq)
  · exact Sum.inl_ne_inr

variable [Fintype V] [DecidableEq V]
theorem truth (G:Graph V E) (a b:E) (ne:a≠b) (side:E→Bool)
    (x:{t:G.Tour//XorGraph.Exclusive G a b t})(e:E):
    (XorGraph.originalEquiv G a b ne x).Uses (step a b side e)↔x.val.Uses e:=by
  have flags:=Tap.original G a b ne x
  unfold step;split_ifs with ha hb
  · subst e;cases side a
    · exact flags.1
    · exact flags.2.1
  · subst e;cases side b
    · exact flags.2.2.1
    · exact flags.2.2.2
  · have h:=XorGraph.original_signal G a b ne x e
    rw [XorGraph.transport,dif_neg ha,dif_neg hb] at h;exact h

def split (a:E) (side:E→Bool) (e:E):Diamond.Edges a:=
  if eq:e=a then .inr (if side e then 3 else 0) else .inl ⟨e,eq⟩
theorem unsplit (a:E) (side:E→Bool) (e:E):Diamond.decode a (split a side e)=e:=by
  unfold split;split_ifs with eq s
  · exact eq.symm
  · exact eq.symm
  · rfl
def splitEmb (a:E) (side:E→Bool):E↪Diamond.Edges a:=⟨split a side,by
  intro x y eq;simpa only [unsplit] using congrArg (Diamond.decode a) eq⟩

theorem splitTruth (G:Graph V E) (a:E) (side:E→Bool) (z:Diamond.Chosen G a) (e:E):
    (Diamond.equivalence G a z).Uses (split a side e) ↔ z.1.val.Uses e:=by
  unfold split;split_ifs with same s
  · subst e;exact iff_of_true (Diamond.exit_edge G a _) z.1.property
  · subst e;exact iff_of_true (Diamond.entry_edge G a _) z.1.property
  · have h:=Diamond.stored G a z e
    rw [Diamond.encode,dif_neg same] at h;exact h
end Paper7.DegreeThreeHamiltonian.PlaneCross.Tails
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Tails.truth
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Tails.splitTruth
