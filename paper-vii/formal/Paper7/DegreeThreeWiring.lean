import Paper7.DegreeThreeXorSignals

/-! Repeated literal XOR replacement. The initial signal names remain
injective and preserve their exact truth values at every stage. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian
open Equiv
open scoped Classical

structure Wired (L:Type) where
  V:Type
  E:Type
  vertexType:Fintype V
  edgeType:Fintype E
  G:Graph V E
  signal:L↪E

namespace Wired
variable {L:Type}
instance (W:Wired L):Fintype W.V:=W.vertexType
instance (W:Wired L):Fintype W.E:=W.edgeType

abbrev Pair (L:Type):={p:L×L // p.1≠p.2}

def step (W:Wired L) (p:Pair L):Wired L where
  V:=W.V⊕Fin 8
  E:=XorGraph.Edges (W.signal p.val.1) (W.signal p.val.2)
  vertexType:=inferInstance
  edgeType:=inferInstance
  G:=XorGraph.graph W.G (W.signal p.val.1) (W.signal p.val.2)
  signal:=W.signal.trans (XorGraph.signalEmbedding (W.signal p.val.1) (W.signal p.val.2))

def Constraint (W:Wired L) (p:Pair L) (t:W.G.Tour):Prop:=
  XorGraph.Exclusive W.G (W.signal p.val.1) (W.signal p.val.2) t
def Accepts (W:Wired L) (ps:List (Pair L)) (t:W.G.Tour):Prop:=∀p∈ps,W.Constraint p t
abbrev Solutions (W:Wired L) (ps:List (Pair L)):={t:W.G.Tour // W.Accepts ps t}

def single (W:Wired L) (p:Pair L):{t:W.G.Tour // W.Constraint p t}≃(W.step p).G.Tour:=
  XorGraph.originalEquiv W.G (W.signal p.val.1) (W.signal p.val.2)
    (fun eq=>p.property (W.signal.injective eq))

theorem single_signal (W:Wired L) (p:Pair L) (t:{t:W.G.Tour // W.Constraint p t}) (l:L):
    (W.single p t).Uses ((W.step p).signal l) ↔ t.val.Uses (W.signal l):=
  XorGraph.original_signal W.G _ _ _ t (W.signal l)

def unpack (W:Wired L) (p:Pair L) (ps:List (Pair L)):
    W.Solutions (p::ps)≃{t:{t:W.G.Tour // W.Constraint p t} // W.Accepts ps t.val} where
  toFun t:=⟨⟨t.val,t.property p (List.mem_cons_self)⟩,
    fun q h=>t.property q (List.mem_cons_of_mem p h)⟩
  invFun t:=⟨t.val.val,by
    intro q h
    rcases List.mem_cons.mp h with eq|tail
    · exact eq ▸ t.val.property
    · exact t.property q tail⟩
  left_inv _:=rfl
  right_inv _:=rfl

def first (W:Wired L) (p:Pair L) (ps:List (Pair L)):
    W.Solutions (p::ps)≃(W.step p).Solutions ps:=
  (W.unpack p ps).trans (Equiv.subtypeEquiv (W.single p) (by
    intro t
    have one (q:Pair L):(W.step p).Constraint q (W.single p t)↔W.Constraint q t.val:=by
      unfold Constraint XorGraph.Exclusive
      have a:=W.single_signal p t q.val.1
      have b:=W.single_signal p t q.val.2
      exact or_congr (and_congr a (not_congr b)) (and_congr b (not_congr a))
    constructor
    · intro h q hq;exact (one q).mpr (h q hq)
    · intro h q hq;exact (one q).mp (h q hq)))

theorem first_signal (W:Wired L) (p:Pair L) (ps:List (Pair L))
    (t:W.Solutions (p::ps)) (l:L):
    (W.first p ps t).val.Uses ((W.step p).signal l) ↔ t.val.Uses (W.signal l):=
  W.single_signal p (W.unpack p ps t).val l

def compile (W:Wired L):List (Pair L)→Wired L
  | []=>W
  | p::ps=>compile (W.step p) ps

def compileEquiv (W:Wired L) (ps:List (Pair L)):
    W.Solutions ps≃(W.compile ps).G.Tour:=match ps with
  | []=>{
      toFun:=Subtype.val
      invFun:=fun t=>⟨t,by intro p h;cases h⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl}
  | p::ps=>(W.first p ps).trans ((W.step p).compileEquiv ps)

theorem compiled_signal (W:Wired L) (ps:List (Pair L)) (t:W.Solutions ps) (l:L):
    (W.compileEquiv ps t).Uses ((W.compile ps).signal l) ↔ t.val.Uses (W.signal l):=by
  induction ps generalizing W with
  | nil=>rfl
  | cons p ps ih=>
    exact (ih (W.step p) (W.first p ps t)).trans (W.first_signal p ps t l)

theorem exact_count (W:Wired L) (ps:List (Pair L)):
    Nat.card (W.Solutions ps)=Nat.card (W.compile ps).G.Tour:=Nat.card_congr (W.compileEquiv ps)

end Wired
end Paper7.DegreeThreeHamiltonian
#print axioms Paper7.DegreeThreeHamiltonian.Wired.compileEquiv
#print axioms Paper7.DegreeThreeHamiltonian.Wired.compiled_signal
