import Paper7.WordMemoryCachedAIGColumnXor

/-! Exactly four declarations survive in the initial carry column and
five in every later column. The AND of the two original literals is
served from the real cache in both cases. -/
namespace Paper7.WordSimulation.Bitonic.PublicAIG
open Std Std.Sat
variable {α : Type} [DecidableEq α]

def link (s : ℕ):AIG.Decl α:=decl (s-1,true) (s+2,false)
def finish (s extra : ℕ):AIG.Decl α:=decl (s,true) (s+2+extra,true)
def firstGraph (G : Graph α) (a b : ℕ):=(xorGraph G a b).push (finish G.nodes.size 0)
def nextGraph (G : Graph α) (a b : ℕ):=((xorGraph G a b).push (link G.nodes.size)).push (finish G.nodes.size 1)

theorem first_column (G : Graph α) (ok:Proper G) (a b : ℕ) (lo:0<a) (d:a<b) (hi:b<G.nodes.size)
    (ca:G.cache (pairA a b)=none) (cb:G.cache (pairB a b)=none):
    let s:=G.nodes.size;let F:=firstGraph G a b
    G.carry (b,false) (a,true) (0,true)=(F,(s+3,true)) ∧ Proper F:=by
  let s:=G.nodes.size;let X:=xorGraph G a b
  obtain ⟨xor_,good,cache⟩:=xor_exact G ok a b lo d hi ca cb
  have size:X.nodes.size=s+3:=xor_size ..
  have neutral:X.andGate (s+2,false) (0,true)=(X,(s+2,false)):=
    true_input X good _ (by change 0<s+2;omega) (good.high _ _ (Or.inr (by change X.nodes.size≤s+2+1;rw [size])))
  have hit:X.andGate (b,false) (a,true)=(X,(s,false)):=cached X (a,true) (b,false) d cache
  have final_:X.andGate (negate (s+2,false)) (negate (s,false))=(firstGraph G a b,(s+3,false)):=by
    change X.andGate (s+2,true) (s,true)=_
    have h:=new_decreasing X good (s,true) (s+2,true) ok.positive (by change s<s+2;omega)
      (good.high _ _ (Or.inr (by change X.nodes.size≤s+2+1;rw [size])))
    rw [size] at h;exact h
  have kept:Proper (firstGraph G a b):=maintained X good (s,true) (s+2,true)
    (by change s<X.nodes.size;rw [size];omega) (by change s+2<X.nodes.size;rw [size];omega)
  refine ⟨?_,kept⟩
  change G.carry (b,false) (a,true) (0,true)=_
  rw [Graph.carry,xor_,neutral,hit,Graph.or,final_];rfl

theorem later_column (G : Graph α) (ok:Proper G) (a b : ℕ) (lo:0<a) (d:a<b) (hi:b<G.nodes.size)
    (ca:G.cache (pairA a b)=none) (cb:G.cache (pairB a b)=none):
    let s:=G.nodes.size;let F:=nextGraph G a b
    G.carry (b,false) (a,true) (s-1,true)=(F,(s+4,true)) ∧ Proper F:=by
  let s:=G.nodes.size;let X:=xorGraph G a b;let Y:=X.push (link s)
  obtain ⟨xor_,good,cache⟩:=xor_exact G ok a b lo d hi ca cb
  have sx:X.nodes.size=s+3:=xor_size ..
  have sy:Y.nodes.size=s+4:=by simp [Y,Graph.push,sx]
  have small:0<s-1:=by dsimp [s];omega
  have combine:X.andGate (s+2,false) (s-1,true)=(Y,(s+3,false)):=by
    have h:=new_decreasing X good (s-1,true) (s+2,false) small (by change s-1<s+2;omega)
      (good.high _ _ (Or.inr (by change X.nodes.size≤s+2+1;rw [sx])))
    rw [sx] at h;exact h
  have pY:Proper Y:=maintained X good (s-1,true) (s+2,false) (by change s-1<X.nodes.size;rw [sx];omega) (by change s+2<X.nodes.size;rw [sx];omega)
  have preserved:Y.cache (pairA a b)=some s:=by
    have ne:a≠s-1:=by dsimp [s];omega
    simp only [Y,link,pairA,lookup_push,Prod.mk.injEq,ne,false_and,if_false]
    exact cache
  have hit:Y.andGate (b,false) (a,true)=(Y,(s,false)):=cached Y (a,true) (b,false) d preserved
  have final_:Y.andGate (negate (s+3,false)) (negate (s,false))=(nextGraph G a b,(s+4,false)):=by
    change Y.andGate (s+3,true) (s,true)=_
    have h:=new_decreasing Y pY (s,true) (s+3,true) ok.positive (by change s<s+3;omega)
      (pY.high _ _ (Or.inr (by change Y.nodes.size≤s+3+1;rw [sy])))
    rw [sy] at h;exact h
  have kept:Proper (nextGraph G a b):=maintained Y pY (s,true) (s+3,true)
    (by change s<Y.nodes.size;rw [sy];omega) (by change s+3<Y.nodes.size;rw [sy];omega)
  refine ⟨?_,kept⟩
  change G.carry (b,false) (a,true) (s-1,true)=_
  rw [Graph.carry,xor_,combine,hit,Graph.or,final_];rfl

end Paper7.WordSimulation.Bitonic.PublicAIG
#print axioms Paper7.WordSimulation.Bitonic.PublicAIG.first_column
#print axioms Paper7.WordSimulation.Bitonic.PublicAIG.later_column
