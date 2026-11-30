import Paper7.DegreeThreePlaneOuterAtlas

/-! The local panel vertex tables glue at exactly the prescribed
ports. These maps identify each local endpoint, including temporary
corners, with a common integral atlas name. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
open Mesh Mesh.Outer
variable {n m q k:ℕ} (T:ExactTable n m)
abbrev Name:=Atom (3*m) m (K T)
inductive LTag|cell (v:Fin 8)|cut (top outer:Bool)|pin (r:Fin 4)
def ltg:Fin 16→LTag:=![.cut true false,.cell 0,.cell 1,.cut false false,.cut true true,.cut false true,.cell 2,.cell 3,
  .cell 4,.cell 5,.cell 6,.cell 7,.pin 0,.pin 1,.pin 2,.pin 3]
def lpt:LTag→Point|.cell v=>leftPt v|.cut b o=>(if o then 160 else 100,if b then 400 else 0)|.pin r=>(180,20+20*(r.val:ℤ))
private theorem lmatch:∀v,lpt (ltg v)=Variable.point v:=by decide

def leftAt (i:Fin (3*m)):LTag→Name T
  | .cell v=>.left (.cell i v)
  | .cut b o=>.left (.join (if b then i.rev.succ else i.rev.castSucc) o)
  | .pin r=>.mid (.pin 0 i.rev r)
def lvar (i:Fin (3*m)) (v:Fin 16):Name T:=leftAt T i (ltg v)

theorem lvar_pos (i:Fin (3*m)) (v:Fin 16):position T (lvar T i v)=move (0,100+400*(i.rev.val:ℤ)) (Variable.point v):=by
  rw [←lmatch];unfold lvar;generalize ltg v=z
  cases z with
  | cell=>rfl
  | cut b o=>
    cases b <;>apply Prod.ext <;>simp [leftAt,position,leftPos,lpt]
    all_goals omega
  | pin r=>
    apply Prod.ext <;>simp [leftAt,position,midPos,lpt]
    all_goals omega

inductive RTag|cell (v:Fin 32)|cut (top:Bool)|pin (t:Fin 3) (r:Fin 4)
def rtg (v:Fin 46):RTag:=
  if h:v.val<24 then .cell ⟨v.val,by omega⟩ else
  if f:v.val<36 then .pin ⟨(v.val-24)/4,by omega⟩ ⟨(v.val-24)%4,Nat.mod_lt _ (by decide)⟩ else
  if v.val<38 then .cut (decide (v.val=37)) else .cell ⟨v.val-14,by omega⟩
def rpt:RTag→Point|.cell v=>rightPt v|.cut b=>(50,if b then 1200 else 0)|.pin t r=>(0,400*(t.val:ℤ)+20+20*(r.val:ℤ))
private theorem rmatch:∀v,rpt (rtg v)=Clause.Figure.point v:=by decide

def rowAt (c:Fin m) (t:Fin 3):Fin (3*m):=⟨3*c.val+t.val,by have:=c.isLt;have:=t.isLt;omega⟩
theorem dest_row (i:Fin (3*m)):dest T i=rowAt (occurrence T i).1 (occurrence T i).2:=by
  have h:=congrArg Fin.val (finProdFinEquiv.apply_symm_apply ((dest T i).cast (Nat.mul_comm ..)))
  change (occurrence T i).2.val+3*(occurrence T i).1.val=(dest T i).val at h
  apply Fin.ext;change (dest T i).val=3*_+_;omega

def rightAt (c:Fin m):RTag→Name T
  | .cell v=>.right (.cell c v)
  | .cut b=>.right (.join (if b then c.succ else c.castSucc))
  | .pin t r=>.mid (.pin (Fin.last (K T+1)) (rowAt c t) r)
def rclause (c:Fin m) (v:Fin 46):Name T:=rightAt T c (rtg v)

theorem rclause_pos (c:Fin m) (v:Fin 46):position T (rclause T c v)=move (180+(Strip.width T:ℤ),100+1200*(c.val:ℤ)) (Clause.Figure.point v):=by
  rw [←rmatch];unfold rclause;generalize rtg v=z
  cases z with
  | cell=>rfl
  | cut b=>cases b <;>apply Prod.ext <;>simp [rightAt,position,rightPos,rpt] <;>omega
  | pin t r=>
    apply Prod.ext <;>simp [rightAt,position,midPos,rpt,rowAt,Strip.width]
    all_goals omega
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.lvar_pos
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Atlas.rclause_pos
