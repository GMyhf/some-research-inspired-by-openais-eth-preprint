import Paper7.WordMemoryCachedAIGCarry

/-! A valid gate cache cannot reference the newest existing gate. The
invariant persists under a real ordered insertion and handles both
operand orders, constant neutrality and previous subterm hits. -/
namespace Paper7.WordSimulation.Bitonic.PublicAIG
open Std Std.Sat
variable {α : Type} [DecidableEq α]

theorem pin_inj {a b : Pin} (e:AIG.Fanin.mk a.1 a.2=AIG.Fanin.mk b.1 b.2):a=b:=by
  exact Prod.ext (by simpa using congrArg AIG.Fanin.gate e) (by simpa using congrArg AIG.Fanin.invert e)
omit [DecidableEq α] in
theorem decl_eq {a b u v : Pin}:(decl (α:=α) a b=decl u v)↔a=u ∧ b=v:=by
  constructor
  · intro same;obtain ⟨left_,right_⟩:=AIG.Decl.gate.inj same;exact ⟨pin_inj left_,pin_inj right_⟩
  · rintro ⟨rfl,rfl⟩;rfl

structure Proper (G : Graph α):Prop where
  positive : 0<G.nodes.size
  consts : ∀p,G.const_ p=if p.1=0 then some p.2 else none
  high : ∀a b,G.nodes.size≤a.1+1 ∨ G.nodes.size≤b.1+1→G.cache (decl a b)=none

theorem lookup_push (G : Graph α) (a b u v : Pin):
    (G.push (decl a b)).cache (decl u v)=if u=a ∧ v=b then some G.nodes.size else G.cache (decl u v):=by
  simp only [Graph.push,Function.update_apply,decl_eq]

theorem maintained (G : Graph α) (good:Proper G) (a b : Pin) (la:a.1<G.nodes.size) (lb:b.1<G.nodes.size):
    Proper (G.push (decl a b)):=by
  refine ⟨by simp [Graph.push],?_,?_⟩
  · intro p;change (match (G.nodes.push (decl a b))[p.1]? with | some .false=>some p.2 | _=>none)=_
    rw [Array.getElem?_push];by_cases end_:p.1=G.nodes.size
    · rw [if_pos end_,if_neg (by have:=good.positive;omega)];rfl
    · rw [if_neg end_];exact good.consts p
  · intro u v cap;simp only [Graph.push,Array.size_push] at cap
    have ne:¬(u=a ∧ v=b):=by rintro ⟨rfl,rfl⟩;omega
    rw [lookup_push,if_neg ne];apply good.high;omega

theorem new_ordered (G : Graph α) (ok:Proper G) (a b : Pin) (lo:0<a.1) (sep:a.1<b.1) (miss:G.cache (decl a b)=none):
    G.gateOrdered a b=(G.push (decl a b),(G.nodes.size,false)):=by
  have l:=ok.consts a;have r:=ok.consts b
  simp only [if_neg (by omega : a.1≠0)] at l;simp only [if_neg (by omega : b.1≠0)] at r
  simp only [Graph.gateOrdered,miss,l,r,if_neg (Nat.ne_of_lt sep)]
theorem new_increasing (G : Graph α) (ok:Proper G) (a b : Pin) (lo:0<a.1) (sep:a.1<b.1) (miss:G.cache (decl a b)=none):
    G.andGate a b=(G.push (decl a b),(G.nodes.size,false)):=by rw [Graph.andGate,if_pos sep,new_ordered G ok a b lo sep miss]
theorem new_decreasing (G : Graph α) (ok:Proper G) (a b : Pin) (lo:0<a.1) (sep:a.1<b.1) (miss:G.cache (decl a b)=none):
    G.andGate b a=(G.push (decl a b),(G.nodes.size,false)):=by rw [Graph.andGate,if_neg (Nat.not_lt_of_gt sep),new_ordered G ok a b lo sep miss]
theorem cached (G : Graph α) (a b : Pin) (sep:a.1<b.1) (found:G.cache (decl a b)=some i):G.andGate b a=(G,(i,false)):=by
  simp [Graph.andGate,Graph.gateOrdered,Nat.not_lt_of_gt sep,found]
theorem true_input (G : Graph α) (good:Proper G) (a : Pin) (pos:0<a.1) (miss:G.cache (decl (0,true) a)=none):
    G.andGate a (0,true)=(G,a):=by
  simp only [Graph.andGate,if_neg (by omega : ¬a.1<0),Graph.gateOrdered,miss,good.consts,if_true,if_neg (Nat.ne_of_gt pos)]

end Paper7.WordSimulation.Bitonic.PublicAIG
#print axioms Paper7.WordSimulation.Bitonic.PublicAIG.maintained
