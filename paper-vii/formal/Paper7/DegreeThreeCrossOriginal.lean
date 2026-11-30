import Paper7.DegreeThreeCrossFive
import Paper7.DegreeThreeXorStructure

/-! Bosboom--Chen--Chung--et al. figure 8, in its full surrounding
graph. The two original exclusive-or conditions are in bijection with
all named Hamiltonian tours of the actual 56-new-vertex expansion,
and every exterior edge keeps its used/unused value. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross
open Equiv Series
open scoped Classical
variable {V E:Type} [Fintype V] [Fintype E] [DecidableEq V]
def spine (G:Graph V E) (a b:E):Wired (XorGraph.Edges a b) where
  V:=V⊕Fin 8
  E:=XorGraph.Edges a b
  vertexType:=inferInstance
  edgeType:=inferInstance
  G:=XorGraph.graph G a b
  signal:=Function.Embedding.refl _
def tracks (a b:E) (j:ℕ):XorGraph.Edges a b:=.inr (rung ⟨j%4,Nat.mod_lt _ (by decide)⟩)
def cert (G:Graph V E) (a b:E) (ne:a≠b):Result (spine G a b) (tracks a b) 4:=
  represent _ _ (fun t j=>compulsory G a b ne t ⟨j%4,Nat.mod_lt _ (by decide)⟩) 4

abbrev Input (G:Graph V E) (a b t u:E):={z:G.Tour//XorGraph.Exclusive G a b z ∧ XorGraph.Exclusive G t u z}
def splitInput (G:Graph V E) (a b t u:E):Input G a b t u≃{z:{x:G.Tour//XorGraph.Exclusive G a b x}//XorGraph.Exclusive G t u z.val} where
  toFun z:=⟨⟨z.val,z.property.1⟩,z.property.2⟩
  invFun z:=⟨z.val.val,z.val.property,z.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem lift_condition (G:Graph V E) (a b t u:E) (ne:a≠b) (z:{x:G.Tour//XorGraph.Exclusive G a b x}):
    XorGraph.Exclusive G t u z.val ↔ XorGraph.Exclusive (spine G a b).G (XorGraph.transport a b t)
      (XorGraph.transport a b u) (XorGraph.originalEquiv G a b ne z):=by
  unfold XorGraph.Exclusive
  have ht:=(XorGraph.original_signal G a b ne z t).symm
  have hu:=(XorGraph.original_signal G a b ne z u).symm
  exact or_congr (and_congr ht (not_congr hu)) (and_congr hu (not_congr ht))

def first (G:Graph V E) (a b t u:E) (ne:a≠b):Input G a b t u≃Five.Old (spine G a b)
    (XorGraph.transport a b t) (XorGraph.transport a b u):=
  (splitInput G a b t u).trans (Equiv.subtypeEquiv (XorGraph.originalEquiv G a b ne) (lift_condition G a b t u ne))

def graph (G:Graph V E) (a b t u:E):Wired (Labels (XorGraph.Edges a b) 4):=
  Five.output (spine G a b) (tracks a b) (XorGraph.transport a b t) (XorGraph.transport a b u)

def original (G:Graph V E) (a b t u:E) (ne:a≠b):Input G a b t u≃(graph G a b t u).G.Tour:=
  (first G a b t u ne).trans (Five.solved (spine G a b) (tracks a b) (cert G a b ne)
    (XorGraph.transport a b t) (XorGraph.transport a b u))

def signal (a b e:E):Labels (XorGraph.Edges a b) 4:=keep 4 (XorGraph.transport a b e)
theorem original_signal (G:Graph V E) (a b t u:E) (ne:a≠b) (z:Input G a b t u) (e:E):
    ((original G a b t u ne) z).Uses ((graph G a b t u).signal (signal a b e))↔z.val.Uses e:=
  (Five.all_labels (spine G a b) (tracks a b) (cert G a b ne) _ _ (first G a b t u ne z) (XorGraph.transport a b e)).trans
    (XorGraph.original_signal G a b ne ⟨z.val,z.property.1⟩ e)

private theorem deck_count {L:Type} (W:Wired L) (track:ℕ→L) (k:ℕ):
    Fintype.card (deck W track k).V=Fintype.card W.V+2*k:=by
  induction k with
  | zero=>simp [deck]
  | succ k ih=>
    change Fintype.card ((deck W track k).V⊕Fin 2)=_
    rw [Fintype.card_sum,Fintype.card_fin,ih];omega

omit [DecidableEq V] in
theorem vertices (G:Graph V E) (a b t u:E):Fintype.card (graph G a b t u).V=Fintype.card V+56:=by
  unfold graph Five.output
  rw [Wired.vertices,deck_count]
  change Fintype.card (V⊕Fin 8)+2*4+8*(Five.pairs _ _).length=_
  rw [Fintype.card_sum,Fintype.card_fin]
  simp only [Five.pairs,List.length_ofFn]
end Paper7.DegreeThreeHamiltonian.PlaneCross
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.original
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.original_signal
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.vertices
