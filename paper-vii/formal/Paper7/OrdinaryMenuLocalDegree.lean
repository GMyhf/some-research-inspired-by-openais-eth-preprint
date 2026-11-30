import Paper7.OrdinaryMenuVertexScopes
import Paper7.OrdinaryMenuLiteralDegree

/-! The port counts are bounded from the original literal occurrences.
The disjoint appended components contribute unary left vertices and
two-port right vertices, independently of the signs and packet labels. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles
open SourceSeats SourceFormula CNFCloning SourceHost SourceFilling NativePhysicalSlots
open OrdinaryMenuProbe NativeNetwork MarkerHost
open scoped Classical
def layoutOf (p:Formula)(δ:ℕ)(three:3≤δ)(small:∀j,Fintype.card (Fiber p.F j)≤δ)(large:SourceSchedule.cutoff δ≤lam p):Layout where
  p:=p
  pos:=by dsimp only [SourceSchedule.cutoff] at large;unfold ar;omega
  room:=capacity p δ large (input_degrees p δ three small).1
    (fun j=>((input_degrees p δ three small).2 j).trans_le (by omega))

namespace Layout
abbrev Left(q:Layout)(v:q.graph.V):={e:q.graph.E//q.graph.left e=v}
abbrev Right(q:Layout)(v:q.graph.W):={e:q.graph.E//q.graph.right e=v}
theorem left_degree(q:Layout)(δ:ℕ)(three:3≤δ)(small:∀x,Fintype.card (Fiber q.p.F x)≤δ)(v:q.graph.V):
    Fintype.card (Left q v)≤δ:=by
  rcases v with (v|v)|v
  · let e:Left q (.inl (.inl v)) ≃ oldRows q.p v:=(Fibres.inl _ _ _).trans (Fibres.inl _ _ _)
    exact (Fintype.card_congr e).trans_le (original_degree _ δ three small v)
  · let e:Left q (.inl (.inr v))≃Unit:=((Fibres.inl _ _ _).trans (Fibres.inr _ _ _)).trans (Fibres.unique v)
    rw [Fintype.card_congr e,Fintype.card_unit];omega
  · let e:Left q (.inr v)≃Unit:=(Fibres.inr _ _ _).trans (Fibres.unique v)
    rw [Fintype.card_congr e,Fintype.card_unit];omega
theorem right_degree(q:Layout)(v:q.graph.W):Fintype.card (Right q v)=2:=by
  rcases v with (v|v)|v
  · let e:Right q (.inl (.inl v))≃Bool:=((Fibres.inl _ _ _).trans (Fibres.inl _ _ _)).trans (Fibres.pair v)
    exact (Fintype.card_congr e).trans Fintype.card_bool
  · let e:Right q (.inl (.inr v))≃Bool:=((Fibres.inl _ _ _).trans (Fibres.inr _ _ _)).trans (Fibres.pair v)
    exact (Fintype.card_congr e).trans Fintype.card_bool
  · let e:Right q (.inr v)≃Bool:=(Fibres.inr _ _ _).trans (Fibres.pair v)
    exact (Fintype.card_congr e).trans Fintype.card_bool

namespace Native.Scopes
theorem left_count(p:Sites true):count p=Fintype.card (Left p.1.l (p.1.q.lefts p.2)):=by
  let e:Fin (count p)≃Left p.1.l (p.1.q.lefts p.2):=
    (Fibres.catalog (active_ true p)).trans (p.1.q.edges.subtypeEquiv (fun _=>decide_eq_true_iff))
  exact (Fintype.card_fin _).symm.trans (Fintype.card_congr e)
theorem right_count(p:Sites false):count p=2:=by
  let e:Fin (count p)≃Right p.1.l (p.1.q.rights p.2):=
    (Fibres.catalog (active_ false p)).trans (p.1.q.edges.subtypeEquiv (fun _=>decide_eq_true_iff))
  exact (Fintype.card_fin _).symm.trans ((Fintype.card_congr e).trans (right_degree ..))
end Native.Scopes
end Layout
end Paper7.OrdinaryMenuPublic.LiteralFiles
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.layoutOf
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.Scopes.right_count
