import Paper7.FinitePrecisionMarkedMenu
import Paper7.OrdinaryMenuCellMass

/-! In the signed-unit placement, count just the marked packets whose two symbols at the retained coordinate are the chosen group. Each slot has both endpoints in that group. -/
noncomputable section
namespace Paper7.MarkedSeats.LocalTemplates
open SourceSeats MarkerBatch MarkerGeometry NativePackets ModeLabels
open scoped Classical BigOperators

variable {a r b b₀ h:ℕ}
abbrev Cells (i:Fin a) (g:Fin r):={c:Cell a r//c.1 i=g ∧ c.2 i=g}
abbrev Sites (h:ℕ) (i:Fin a) (g:Fin r):=Cells i g × Fin h × Slot a

def block {i:Fin a} {g:Fin r} (u:Sites h i g):Fin (blocks a r h):=
  (key a r h).symm (u.1.val,u.2.1)

variable (q:Copies b ≃ Copies b₀ ⊕ (Fin h×Batch a)) (i:Fin a) (g:Fin r)

theorem local_symbol (u:Sites h i g) (side:Bool):
    (placement q i).template (block u) side=g:=by
  cases side <;> simp [placement,block,u.1.property.1,u.1.property.2]

theorem both_ends (u:Sites h i g) (v:Batch a) (side:Bool):
    symbols (r:=r) (b:=b) i ((placement q i).packet (block u,v)) side=g:=
  (congrFun ((placement q i).orientation (block u) v) side).trans (local_symbol q i g u side)

def row (u:Sites h i g):RowSlots (placement q i) g:=
  ⟨(block u,u.2.2),local_symbol q i g u _⟩

theorem row_injective:Function.Injective (row q i g):=by
  intro u v same
  have keys: (u.1.val,u.2.1)=(v.1.val,v.2.1):=
    (key a r h).symm.injective (congrArg (fun z:RowSlots (placement q i) g=>z.val.1) same)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst keys))
    (Prod.ext (congrArg Prod.snd keys) (congrArg (fun z:RowSlots (placement q i) g=>z.val.2) same))

theorem marked_count (half:b=2*b₀) (balanced:b₀*4=h*Fintype.card (Batch a)):
    2*(r*r)*(Fintype.card (Sites h i g)*Fintype.card (Batch a))=wires (full a (pages a r b)):=by
  have cells:Fintype.card (Cells i g)*(r*r)=Fintype.card (Cell a r):=(OrdinaryMenuCells.cardinalities i g).2
  calc
    _=(Fintype.card (Cells i g)*(r*r))*(2*(h*Fintype.card (Batch a)))*2^a:=by
      simp only [Sites,Slot,Fintype.card_prod,Fintype.card_fin]
      ring
    _=Fintype.card (Cell a r)*(b*4)*2^a:=by rw [cells,←balanced,half];ring
    _=wires (full a (pages a r b)):=by simp [wires,full,pages]

theorem pure_exponent (half:b=2*b₀) (balanced:b₀*4=h*Fintype.card (Batch a)):
    Fintype.card (Sites h i g)*Fintype.card (Batch a)/8=wires (full a (pages a r b))/(16*(r*r)):=by
  have count:=marked_count i g half balanced
  have rp:0<r:=g.isLt.bot_lt
  rw [←count,show 16*(r*r)=(2*(r*r))*8 by ring,←Nat.div_div_eq_div_mul]
  rw [Nat.mul_div_cancel_left _ (by positivity : 0<2*(r*r))]

#print axioms both_ends
#print axioms row_injective
#print axioms marked_count
#print axioms pure_exponent
end Paper7.MarkedSeats.LocalTemplates
