import Paper7.AlgebraPermissionExposedPositiveReply
import Paper7.AlgebraPermissionExposedOrderedReplies

/-! Every one of the original grid's positive-fill chronological
queries returns the same sign rule, determined by the original h.
A common polynomial capacity follows from their actual native
word precisions and leaves each individual precision intact. -/
set_option maxHeartbeats 1700000
namespace Paper7.PermissionExposedOrderedRaw
open DefinitionalCNF CNFCloning PermissionExposedOrderedPath PermissionExposedOrderedRows
  PermissionClauseSubdivision PermissionExposedGeometry PermissionExposedRun PermissionExposedUsed
  PermissionExposedOrderedReplies PermissionExposedReturnedSource PermissionTransferRank
  PermissionExposedPositiveReply PermissionUniversalIndexedCNF PermissionDiagonalOrder
open scoped Classical
attribute [local instance] Classical.propDecidable

variable {n:ℕ} (F:CNF (Fin n))
local notation "h" => Fintype.card (Position F)
local notation "G" => trimmed F
def pathSize (u:Sample h):ℕ:=(PermissionExposedOriginal.lettersOf G (index_ F u)).length

theorem occurrence (u:Sample h):Fintype.card (Position (query_ F u))=(2*pathSize F u+1)*h:=by
  let l:=PermissionExposedOriginal.path G (index_ F u)
  let C:=clauseList G l
  have eq:=Fintype.card_congr (renumber C (rowIds G (pathSize F u)))
  exact eq.trans ((PermissionClauseDegrees.ports G l).trans (congrArg ((2*pathSize F u+1)*·) (PermissionExposedOriginalBudget.same_count F)))

theorem mass_input (u:Sample h):PermissionUniversalLinearSize.base (s (query_ F u)) (m (query_ F u))≤
    n+F.length+2+(36*h+2)*h:=by
  let k:=pathSize F u;let H:=query_ F u
  have old:=PermissionExposedOriginalBudget.same_count F
  have uses:Fintype.card (Used F)≤n:=by simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun v:Fin n=>v∈Set.range (owner F))
  have rows:H.length=F.length+h*k:=by
    change (List.ofFn _).length=_
    rw [List.length_ofFn,PermissionExposedUsed.length_,←measured,old];rfl
  have vars:Fintype.card (Var G k)=Fintype.card (Used F)+h*k:=by
    simp only [Var,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,old]
  have occ:=occurrence F u
  have kmax:k≤6*h:=by
    have a:=PermissionClausePath.length (index_ F u).1 (index_ F u).2.1 (index_ F u).2.2
    exact a.trans_eq (congrArg (6*·) old)
  have hh:=Nat.mul_le_mul_left h kmax
  change Fintype.card (Var G k)+H.length+2*Fintype.card (Position H)+2≤_
  have mass:Fintype.card (Position H)=(2*k+1)*h:=occ
  nlinarith only [vars,rows,mass,uses,hh]

def height (n m edges:ℕ):=(2^131072+2*PermissionUniversalLinearSize.constant)*(n+m+2+(36*edges+2)*edges)
def bound (n m edges p H dt:ℕ):=let U:=height n m edges;p+8*H*dt+8*(3*U)*(U+1)

theorem capacity (u:Sample h) (p P dt:ℕ):precision (query_ F u) p P dt≤bound n F.length h p P dt:=by
  let G':=query_ F u;let lm:=PermissionUniversalLinearSize.exp (s G') (m G');let U:=height n F.length h
  have sh:=mass_input F u
  have power_:2^lm≤U:=(PermissionUniversalLinearSize.bounds (s G') (m G')).2.2.trans
    (Nat.mul_le_mul_left _ sh)
  have g:PermissionExposedRun.total G'≤3*U:=by
    change 3*2^(lm-2)≤3*U;exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans power_)
  have wide:=PermissionUniversalLinearSize.powers (s G') (m G')
  have wt:PermissionExposedGeometry.k G'+2+1≤U+1:=by
    have wle:PermissionUniversalLinearSize.width (s G') (m G')≤lm:=by omega
    have scale:lm≤U:=Nat.lt_two_pow_self.le.trans power_
    change PermissionUniversalLinearSize.width (s G') (m G')-2+2+1≤_;omega
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 8 g) wt) _

noncomputable def sample (u:Sample h):ℤ:=PermissionUniversalSoft.soft (PermissionUniversalSoft.formula G) (PermissionTransferResponse.integer u)
theorem raw (u:Sample h) (geo:Geometry (query_ F u)) (j p P dt:ℕ):
    let width:=precision (query_ F u) p P dt;let target:=sample F u
    let pol:=fun _:ExposureSeats.Units geo.slot=>true
    0<width ∧ 2*target.natAbs<2^width ∧
    child (query_ F u) geo pol j=(-1:FinitePrecision.Word width)^h*(target:FinitePrecision.Word width) ∧
    probe (query_ F u) geo pol=(-1:FinitePrecision.Word width)^h*(target:FinitePrecision.Word width):=by
  let Q:=query_ F u;let w:=precision Q p P dt;let pol:=fun _:ExposureSeats.Units geo.slot=>true
  have used_:=PermissionExposedOrderedPath.used G (PermissionExposedUsed.used F) (index_ F u)
  have soft_:PermissionUniversalSoft.soft (PermissionUniversalSoft.formula Q) PermissionUniversalPath.mat=sample F u:=by
    have a:=PermissionExposedRun.physical Q geo pol used_ j p P dt
    exact a.symm.trans (reading F u geo pol j p P dt)
  obtain ⟨positive,big⟩:=size_ Q geo used_ p P dt
  have zero:(2:FinitePrecision.Word w)^w=0:=by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^w)
  have pair:=readings Q geo j w (by rw [pow_succ,zero,zero_mul])
  have even_:(Fintype.card (Position Q))%2=h%2:=by
    rw [occurrence,show (2*pathSize F u+1)*h=2*(pathSize F u*h)+h by ring];omega
  have signed_:(-1:FinitePrecision.Word w)^(Fintype.card (Position Q))=(-1)^h:=by rw [power,power,even_]
  rw [soft_] at big;refine ⟨positive,big,?_,?_⟩
  · exact pair.1.trans (congrArg₂ (·*·) signed_ (congrArg (fun z:ℤ=>(z:FinitePrecision.Word w)) soft_))
  · exact pair.2.trans (congrArg₂ (·*·) signed_ (congrArg (fun z:ℤ=>(z:FinitePrecision.Word w)) soft_))

#print axioms capacity
#print axioms raw
end Paper7.PermissionExposedOrderedRaw
