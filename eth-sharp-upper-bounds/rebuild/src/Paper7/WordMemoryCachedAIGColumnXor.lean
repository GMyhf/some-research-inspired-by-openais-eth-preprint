import Paper7.WordMemoryCachedAIGFresh

/-! The two complementary atom pairs allocate precisely two distinct
nodes. The XOR then allocates a third node. The first of the three
remains in the original cache for its later carry reuse. -/
namespace Paper7.WordSimulation.Bitonic.PublicAIG
open Std Std.Sat
variable {α : Type} [DecidableEq α]

def pairA (a b : ℕ):AIG.Decl α:=decl (a,true) (b,false)
def pairB (a b : ℕ):AIG.Decl α:=decl (a,false) (b,true)
def pairX (s : ℕ):AIG.Decl α:=decl (s,true) (s+1,true)
def xorGraph (G : Graph α) (a b : ℕ):Graph α:=((G.push (pairA a b)).push (pairB a b)).push (pairX G.nodes.size)
theorem xor_size (G : Graph α) (a b : ℕ):(xorGraph G a b).nodes.size=G.nodes.size+3:=by simp [xorGraph,Graph.push]
theorem xor_exact (G : Graph α) (ok:Proper G) (a b : ℕ) (lo:0<a) (diff:a<b) (hi:b<G.nodes.size)
    (first_:G.cache (pairA a b)=none) (second:G.cache (pairB a b)=none):
    let X:=xorGraph G a b
    G.xor (b,false) (a,true)=(X,(G.nodes.size+2,false)) ∧ Proper X ∧ X.cache (pairA a b)=some G.nodes.size:=by
  let s:=G.nodes.size
  let g1:=G.push (pairA a b);let g2:=g1.push (pairB a b);let g3:=g2.push (pairX s)
  have e1:G.andGate (b,false) (a,true)=(g1,(s,false)):=new_decreasing G ok _ _ lo diff first_
  have p1:Proper g1:=maintained G ok _ _ (by change a<G.nodes.size;omega) hi
  have sz1:g1.nodes.size=s+1:=by simp [g1,Graph.push,s]
  have sz2:g2.nodes.size=s+2:=by simp [g2,Graph.push,sz1]
  have m1:g1.cache (pairB a b)=none:=by simp [g1,pairA,pairB,lookup_push];exact second
  have e2:g1.andGate (negate (b,false)) (negate (a,true))=(g2,(s+1,false)):=by
    change g1.andGate (b,true) (a,false)=_;rw [new_decreasing g1 p1 (a,false) (b,true) lo diff m1,sz1];rfl
  have p2:Proper g2:=maintained g1 p1 _ _ (by change a<g1.nodes.size;rw [sz1];dsimp [s];omega) (by change b<g1.nodes.size;rw [sz1];dsimp [s];omega)
  have m2:g2.cache (pairX s)=none:=p2.high (s,true) (s+1,true) (Or.inr (by rw [sz2]))
  have e3:g2.andGate (negate (s,false)) (negate (s+1,false))=(g3,(s+2,false)):=by
    change g2.andGate (s,true) (s+1,true)=_
    rw [new_increasing g2 p2 (s,true) (s+1,true) ok.positive (Nat.lt_succ_self _) m2,sz2];rfl
  have p3:Proper g3:=maintained g2 p2 _ _ (by change s<g2.nodes.size;rw [sz2];omega) (by change s+1<g2.nodes.size;rw [sz2];omega)
  have saved:g3.cache (pairA a b)=some s:=by
    have different:a≠s:=by dsimp [s];omega
    simp [g3,g2,g1,pairX,pairA,pairB,lookup_push,different,s]
  exact ⟨by simp only [Graph.xor,e1,e2,e3];exact rfl,p3,saved⟩

end Paper7.WordSimulation.Bitonic.PublicAIG
#print axioms Paper7.WordSimulation.Bitonic.PublicAIG.xor_exact
