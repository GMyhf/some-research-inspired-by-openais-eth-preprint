import Paper7.CircuitOracleWitnessRowFields

namespace Paper7.CircuitLanguages.Relativized.WitnessPlan
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Gates Counter.MarkScan CompactWords CompactMemory
open WitnessSearch CompactOutput

def start_ (P : Params d):=(P.b.times (.constant 3)).plus (.constant 1)
def length_ (P : Params d):=(P.s.minus P.b).minus (start_ P)
def wideSlot (p j : Term d):Slot d:=
  let f:=readLane p 2
  choose (readLane p 0) (branch j (.constant 0) (always (.fixed false)) (branch j (.constant 1) (always f) skip)) (singleton_ j f)
def bodyPlan (P : Params d):WitnessRows.Plan d:=⟨length_ P,fun i j=>wideSlot ((start_ P).plus i) j⟩

theorem cell_slot (p j : Term d) (v : Fin d→ℕ) (m : ℤ→Bool) (e : Entry)
    (tag:lane m (p.eval v) 0=lowTag e.1) (vbit:lane m (p.eval v) 2=e.2):
    (wideSlot p j).see v m=(widen e)[j.eval v]?:=by
  simp only [wideSlot,see_choose,CompactWords.read,see_branch,see_always,see_skip,see_single,Term.eval,tag,vbit]
  obtain ⟨t,b⟩:=e
  cases h:j.eval v with
  | zero=>cases t <;>rfl
  | succ n=>cases n with | zero=>cases t <;>rfl | succ n=>cases t <;>rfl

theorem body_fits (P : Params d) (c : Circuit w) (v : Fin d→ℕ) (m : ℤ→Bool) (h:Known P c v m):
    WitnessRows.Fits (bodyPlan P) v m ((body c).map widen):=by
  have eq:=sizes c
  have st:(start_ P).eval v=(first c).length:=by
    simp only [start_,Term.plus,Term.eval,Bin.eval,Term.times_value,h.b_];omega
  have ln:(length_ P).eval v=(body c).length:=by
    change P.s.eval v-P.b.eval v-(start_ P).eval v=_;rw [h.s_,h.b_,st];omega
  refine ⟨by simpa only [bodyPlan,List.length_map] using ln,?_⟩
  intro i j hi
  have small:i.eval v<(body c).length:=by simpa only [List.length_map] using hi
  let p:=(start_ P).plus i
  have pp:p.eval v=(first c).length+i.eval v:=by change (start_ P).eval v+i.eval v=_;rw [st]
  obtain ⟨bound,source⟩:=body_cell c (i.eval v) small
  have cap:=h.mem_.enough
  have preserve (b : ℕ) (short:b≤2):lane m (p.eval v) b=lane (memory (entries c)) ((first c).length+i.eval v) b:=by
    rw [pp];apply h.mem_.memory_.lane;unfold flagBase;omega
  have tag:lane m (p.eval v) 0=lowTag (body c)[i.eval v].1:=(preserve 0 (by decide)).trans ((tags (entries c) _ bound).1.trans (congrArg (fun a : Entry=>lowTag a.1) source))
  have data_:lane m (p.eval v) 2=(body c)[i.eval v].2:=(preserve 2 (by decide)).trans ((position (entries c) _ bound).2.trans (congrArg Prod.snd source))
  change (wideSlot p j).see v m=_
  rw [List.getElem_map]
  exact cell_slot p j v m _ tag data_

end Paper7.CircuitLanguages.Relativized.WitnessPlan
#print axioms Paper7.CircuitLanguages.Relativized.WitnessPlan.body_fits
