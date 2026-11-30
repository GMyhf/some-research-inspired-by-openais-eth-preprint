import Paper7.AlgebraPermissionDiagonalPairing
import Paper7.AlgebraPermissionDiagonalLayout
import Paper7.AlgebraPermissionUniversalLiteralPadding

/-! Source dimensions and concrete reserved page names in the pure
layout. The old clause file is counted in its own order, with one
whole private packet per original physical old endpoint. -/
set_option maxHeartbeats 1300000
namespace Paper7.PermissionDiagonalGeometry
open DefinitionalCNF CNFCloning SourceSeats PermissionDiagonalCNF PermissionDiagonalOrder
  PermissionDiagonalPorts PermissionDiagonalPairing PermissionDiagonalSchedule
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (F:CNF V) (j:ℕ)
abbrev bank:=copies (total F) j
abbrev G:=actual F (bank F j)
abbrev s₁:=Fintype.card V+F.length+5*bank F j
def m₁:=2*total (G F j)
def order_:=width (s₁ F j) (m₁ F j)-2
def copies_:=reps (s₁ F j) (m₁ F j)
abbrev mass_:=PermissionUniversalSchedule.mass (lam (s₁ F j) (m₁ F j))
abbrev Keep:=Segments F j
abbrev Spare:=PermissionDiagonalPairing.Rest (Position F) (total F) j

theorem span:order_ F j+2=width (s₁ F j) (m₁ F j):=by
  have:=(limits (s₁ F j) (m₁ F j)).1;unfold order_;omega

def gamma:Word (order_ F j+2) 64:=fun _=>0

def names:((Keep F j⊕Spare F j)×Bool)≃Fin (m₁ F j):=
  (all_ F j).trans (((Equiv.prodCongr (numbering (G F j)) finTwoEquiv.symm).trans finProdFinEquiv).trans
    (finCongr (Nat.mul_comm _ _)))

def ids:((Keep F j⊕Spare F j)×Bool)↪Copies (copies_ F j):=
  let h:m₁ F j≤copies_ F j*4:=by
    have h:=packet_capacity (s₁ F j) (m₁ F j)
    simpa [Copies,Fintype.card_prod,copies_] using h
  (names F j).toEmbedding.trans ((Fin.castLEEmb h).trans finProdFinEquiv.symm.toEmbedding)

theorem seats:Fintype.card (Seat (order_ F j+2) 64 (copies_ F j))=mass_ F j:=by
  rw [span];exact mass_eq .. 

omit [Fintype V] in
theorem paired:Fintype.card (Keep F j)+Fintype.card (Spare F j)=Fintype.card (Position (G F j)):=by
  have h:=Fintype.card_congr (all_ F j)
  change Fintype.card ((Keep F j⊕Spare F j)×Bool)=Fintype.card (Position (G F j)×Bool) at h
  rw [Fintype.card_prod (α:=Keep F j⊕Spare F j),Fintype.card_sum,Fintype.card_prod (α:=Position (G F j)),Fintype.card_bool] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide:0<2) h

noncomputable instance vacFinite:Fintype (PermissionUniversalSeats.Vac (gamma F j) (ids F j)):=
  Subtype.fintype _

abbrev Units:=PermissionDiagonalSeats.Units (gamma F j) (ids F j)
noncomputable abbrev file:=PermissionUniversalLiteralPadding.finalFormula (G F j) (Units F j)

theorem counts:2*Fintype.card (Position (G F j))+2*Fintype.card (Units F j)=mass_ F j:=by
  have eq:=Fintype.card_congr (PermissionDiagonalSeats.positions (gamma F j) (ids F j) (all_ F j))
  rw [seats] at eq;change Fintype.card ((Position (G F j)×Bool)⊕(Units F j×Bool))=_ at eq
  rw [Fintype.card_sum, Fintype.card_prod (Position (G F j)) Bool, Fintype.card_prod (Units F j) Bool, Fintype.card_bool] at eq;omega

theorem records:
    let s:=Fintype.card (Var (V:=V) (bank F j)⊕Units F j)+(file F j).length
    s=mass_ F j+s₁ F j-m₁ F j ∧ Nat.clog 2 s=lam (s₁ F j) (m₁ F j):=by
  have s:= (PermissionUniversalLiteralPadding.sizes (G F j) (Units F j)).2
  have l:= (sizes F (bank F j)).1
  have r:= (sizes F (bank F j)).2
  have m:=counts F j
  rw [measured] at m
  have eq:Fintype.card (Var (V:=V) (bank F j)⊕Units F j)+(file F j).length=mass_ F j+s₁ F j-m₁ F j:=by
    change Fintype.card (Var (V:=V) (bank F j)⊕Units F j)+(file F j).length=_
      at s
    change (G F j).length=_ at r
    rw [l,r] at s;dsimp only [s₁,m₁];omega
  exact ⟨eq,eq ▸ PermissionDiagonalSchedule.records (s₁ F j) (total (G F j))⟩

noncomputable def models:{x:Var (V:=V) (bank F j)⊕Units F j→Bool // Holds (file F j) x}≃
    {x:V→Bool // Holds F x}:=(PermissionUniversalLiteralPadding.models (G F j) (Units F j)).trans (solution F (bank F j))

theorem precision (p H dt:ℕ):
    8*mass_ F j<p+8*H*dt+8*mass_ F j*(order_ F j+2+1):=by
  have pos:0<mass_ F j:=by unfold mass_ PermissionUniversalSchedule.mass;positivity
  nlinarith only [pos,Nat.zero_le ((order_ F j)*(mass_ F j)),Nat.zero_le p,Nat.zero_le (8*H*dt)]

#print axioms names
#print axioms ids
#print axioms counts
#print axioms records
#print axioms precision
end Paper7.PermissionDiagonalGeometry
