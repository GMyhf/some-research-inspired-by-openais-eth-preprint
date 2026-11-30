import Paper7.AlgebraPermissionPairStages
import Paper7.AlgebraPermissionPairPhysical

/-! The whole four-vertex restriction, including noncrossing pairs. Exactly
the marked pins owned by the sender are serialized; every other literal
is a physically available receiver wire. -/
namespace Paper7.PermissionPairWhole
open CopyCuts SwitchDigitCNF NativePortGrid PermissionPairCircuit PermissionPairPacking WordSimulation
open BinaryPanel (enc gateBudget)
open PermissionBudget (blocks)
open scoped Classical
noncomputable section
variable {N K k:ℕ} (large:2≤N) (fit:4*k≤N) (σ:Equiv.Perm (Fin N))
  (pick:Fin k→Bool→Fin 3) (rep:Edge N→Fin K) (cut:Port N K→Bool)

abbrev Tagged (k:ℕ):=Fin k×Bool
def tag:Inputs k→Tagged k:=Sum.elim (fun i=>(i,false)) (fun i=>(i,true))
def port (t:Tagged k):Port N K:=pin large fit σ pick rep t.1 t.2
abbrev Owned:={t:Tagged k // cut (port large fit σ pick rep t)=false}
abbrev Right (cut:Port N K→Bool):={p:Port N K // cut p=true}
abbrev num:=Fintype.card (Owned large fit σ pick rep cut)

theorem count_bits:num large fit σ pick rep cut≤2*k:=by
  simpa [num,mul_comm] using Fintype.card_subtype_le (fun t:Tagged k=>cut (port large fit σ pick rep t)=false)

def index:=Fintype.equivFin (Owned large fit σ pick rep cut)

def layout (i:Inputs k):Fin (num large fit σ pick rep cut) ⊕ Right cut:=
  let t:=tag i
  if h:cut (port large fit σ pick rep t)=false then .inl (index large fit σ pick rep cut ⟨t,h⟩)
  else .inr ⟨port large fit σ pick rep t,Bool.eq_true_of_not_eq_false h⟩

def extraction (x:Side cut false) (i:Fin (num large fit σ pick rep cut)):Bool:=
  let t:Owned large fit σ pick rep cut:=(index large fit σ pick rep cut).symm i
  x ⟨port large fit σ pick rep t.val,t.property⟩

def sender (x:Side cut false):ℕ:=pack (extraction large fit σ pick rep cut x)

theorem lookup (x:Side cut false) (y:Side cut true) (i:Inputs k):
    Sum.elim (extraction large fit σ pick rep cut x) y (layout large fit σ pick rep cut i)=
      fill cut x y (port large fit σ pick rep (tag i)):=by
  by_cases h:cut (port large fit σ pick rep (tag i))=false
  · simp [layout,extraction,fill,h]
  · simp [layout,fill,h]

def program (d:Bool):Block (Fin (num large fit σ pick rep cut) ⊕ Right cut) (Fin (k+1)):=
  let r:=num large fit σ pick rep cut
  PermissionPairLayout.program (layout large fit σ pick rep cut) (k+1) (PermissionPairLayout.length r) (PermissionPairLayout.positive r) d

theorem price (d:Bool):(program large fit σ pick rep cut d).gates≤
    4+PermissionPhysicalCost.polynomial (2*k+2)+5*k*gateBudget (k+1):=by
  have h:=count_bits large fit σ pick rep cut
  exact PermissionPairLayout.price _ _ _ (by omega) (by omega) (by omega) (by omega)

theorem run (s:Fin k→Bool→Bool) (root:Fin N) (d:Bool):
    let r:=num large fit σ pick rep cut
    let g:=setting fit σ pick rep s
    let x:Side cut false:=fun p=>g p.val
    let y:Side cut true:=fun p=>g p.val
    let msg:=sender large fit σ pick rep cut x
    msg<2^r ∧ (program large fit σ pick rep cut d).run (Sum.elim (enc r (msg:ℤ)) y)=enc (k+1) (answer root d g) ∧
      answer root d g<2^(k+1):=by
  let r:=num large fit σ pick rep cut
  let g:=setting fit σ pick rep s
  let x:Side cut false:=fun p=>g p.val
  let y:Side cut true:=fun p=>g p.val
  let u:=extraction large fit σ pick rep cut x
  let msg:=pack u
  have wire:enc r (msg:ℤ)=u:=by funext i;rw [wordBit];change (pack u).testBit i.val=_;rw [bit,dif_pos i.isLt]
  have eq_ (i:Inputs k):Sum.elim u y (layout large fit σ pick rep cut i)=s (tag i).1 (tag i).2:=by
    rw [lookup]
    have whole (p:Port N K):fill cut x y p=g p:=by by_cases h:cut p=true <;> simp [fill,x,y,h]
    rw [whole];exact exposes large fit σ pick rep s _ _
  have sol:answer root d g=∏i,value d (s i false) (s i true):=by
    rw [answer,physical_paths large fit σ pick rep root s]
    cases d with
    | false=>rfl
    | true=>exact decide_value (fun i=>s i false) (fun i=>s i true)
  change msg<2^r ∧ (program large fit σ pick rep cut d).run (Sum.elim (enc r (msg:ℤ)) y)=enc (k+1) (answer root d g) ∧ _
  refine ⟨bounded u,?_,by rw [sol];exact fits d _ _⟩
  rw [wire,program,PermissionPairLayout.run,sol]
  congr 2;apply Finset.prod_congr rfl;intro i _;dsimp only;rw [eq_,eq_];rfl

#print axioms count_bits
#print axioms price
#print axioms run
end
end Paper7.PermissionPairWhole
