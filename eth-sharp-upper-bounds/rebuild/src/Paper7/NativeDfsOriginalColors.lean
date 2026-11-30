import Paper7.NativeDfsRectangleBudget

/-! Extend every actual sparse mode address to its concrete row-major
packet/tile slots. Only slots with distinct source/destination tags
are live. Summing degree and weight in this representation gives the
original typed recurrence integrals exactly. -/
noncomputable section
namespace Paper7.NativeDfsBudget.Original
open ModeLabels SelectedRows SelectedPacket NativePacketSum SelectedRecurrence NativeModeCount Rectangle
open scoped BigOperators

abbrev Place (B d:ℕ):=Fin B×Tile d
def Enabled (s:Symbols B G) (p:Place B d):Prop:=src s p.1 p.2≠dst s p.1 p.2
instance (s:Symbols B G) (p:Place B d):Decidable (Enabled s p):=inferInstanceAs (Decidable (_≠_))

def positions (s:Symbols B G) (d:ℕ):Color s d≃{p:Place B d // Enabled s p} where
  toFun c:=⟨(c.2.1,c.2.2.val),fun same=>c.2.2.property.1 (same.trans c.2.2.property.2)⟩
  invFun p:=⟨dst s p.val.1 p.val.2,p.val.1,⟨p.val.2,p.property,rfl⟩⟩
  left_inv c:=by rcases c with ⟨g,p,r,h⟩;obtain ⟨_,eq_⟩:=h;subst g;rfl
  right_inv _:=rfl

def dense (s:Symbols B G) (β:Address s d n) (p:Place B d) (j:Fin n):ℕ:=
  if h:Enabled s p then exponent s β ((positions s d).symm ⟨p,h⟩) j else 0

theorem at_color (s:Symbols B G) (β:Address s d n) (c:Color s d) (j:Fin n):
    dense s β (c.2.1,c.2.2.val) j=exponent s β c j:=by
  change dense s β ((positions s d) c).val j=_
  simp only [dense,dif_pos ((positions s d) c).property]
  exact congrArg (fun k=>exponent s β k j) ((positions s d).symm_apply_apply c)

theorem colored_sum (s:Symbols B G) (β:Address s d n) (F:Fin n→ℕ→ℕ) (zero_:∀j,F j 0=0):
    (∑p:Place B d,∑j,F j (dense s β p j))=∑c:Color s d,∑j,F j (exponent s β c j):=by
  classical
  let S:Set (Place B d):={p|Enabled s p}
  let H:=fun (c:Color s d)=>∑j,F j (exponent s β c j)
  let f:=fun p:Place B d=>∑j,F j (dense s β p j)
  have conv:(∑p,f p)=∑p:S,H ((positions s d).symm p):=by
    apply Finset.sum_congr_set
    · intro p hp;change (∑j,F j (dense s β p j))=_
      simp only [dense,dif_pos (show Enabled s p from hp)];rfl
    · intro p hp;change (∑j,F j (dense s β p j))=0
      simp only [dense,dif_neg (show ¬Enabled s p from hp),zero_,Finset.sum_const_zero]
  exact conv.trans ((positions s d).symm.sum_comp H)

theorem pick_degree (s:Symbols B G) (β:Pick (Modes s d n) m):
    totalDegreeOf β=∑c:Color s d,∑j,exponent s (fromPick s β) c j:=by
  simp only [totalDegreeOf,Fintype.sum_prod_type,Finsupp.degree_eq_sum,Fintype.sum_sigma,exponent,fromPick]
  rw [Finset.sum_comm]

def wire (s:Symbols B G) (β:Address s d n):List ℕ:=
  let C:=B*2^(d+1)
  List.ofFn (fun i:Fin (C*n)=>let k:=finProdFinEquiv.symm i
    dense s β (finProdFinEquiv.symm k.1) k.2)

theorem wire_len (s:Symbols B G) (β:Address s d n):(wire s β).length=(B*2^(d+1))*n:=List.length_ofFn

theorem read_wire (s:Symbols B G) (β:Address s d n) (c:Fin (B*2^(d+1))) (j:Fin n):
    bits _ _ (wire s β) (wire_len s β) c j=dense s β (finProdFinEquiv.symm c) j:=by
  simp only [bits,wire,List.getElem_ofFn]
  exact congrArg (fun k=>dense s β (finProdFinEquiv.symm k.1) k.2) (finProdFinEquiv.symm_apply_apply (c,j))

theorem sum_wire (s:Symbols B G) (β:Address s d n) (F:Fin n→ℕ→ℕ) (zero_:∀j,F j 0=0):
    (∑c:Fin (B*2^(d+1)),∑j,F j (bits _ _ (wire s β) (wire_len s β) c j))=
       ∑k:Color s d,∑j,F j (exponent s β k j):=by
  simp only [read_wire]
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun p:Place B d=>∑j,F j (dense s β p j))]
  exact colored_sum s β F zero_

end Paper7.NativeDfsBudget.Original
#print axioms Paper7.NativeDfsBudget.Original.sum_wire
