import Paper7.OrdinaryMenuLocalDegree
import Paper7.OrdinaryMenuBoundaryLiteralNumbers
import Paper7.NativeGraphActiveDegrees
import Paper7.AlgebraTaperedMesh

/-! On the original root, the active-site check bounds degrees as a
function of its own scale. Substituting that actual bound into the
conditional-expectation estimates proves both original packings fit
whenever the printed mesh has a retained point. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.Actual
open NativePhysicalSlots SourceFormula CNFCloning
open scoped Classical

def bound (k:ℕ):ℕ:=max 3 (Packing.degree (2^k) 1)

theorem dyadic (k:ℕ):bound k≤2^(k/1000+2):=by
  have four:2^2≤2^(k/1000+2):=Nat.pow_le_pow_right (by decide:0<2) (by omega)
  change 4≤2^(k/1000+2) at four
  have ratio:=Packing.ratio_cap (2^k) 1 (by decide)
  rw [Nat.div_one,Nat.log2_two_pow] at ratio
  exact max_le (by omega) (max_le (by omega) ratio)

theorem fits_clock (k:ℕ) (mesh:131072≤k):SourceSchedule.cutoff (bound k)≤k:=by
  have h:=dyadic k
  have nonzero:0<2^(k/1000+2):=Nat.two_pow_pos _
  have next:bound k+1≤2^(k/1000+3):=by
    change bound k+1≤2^(k/1000+2+1)
    rw [pow_succ]
    omega
  have log_:= (Nat.clog_le_iff_le_pow (by decide:1<2)).mpr next
  exact max_le mesh (by omega)

theorem positive (p:Formula) (t:NativeMesh.Points (ar p) (lam p/131072)):0<ar p:=by
  have mesh:=Nat.zero_lt_of_lt t.property.2
  change 0<2*(lam p/131072)
  omega

theorem occurrences_of_ports (p:Formula) (D:ℕ)
    (checked:∀v,Fintype.card {j:Fin (M0 p)//left p j=v}≤D) (i:Fin p.n):
    Fintype.card (Fiber p.F i)≤D:=by
  let v:Fin (s0 p):=finSumFinEquiv (Sum.inl i)
  let e:{j:Fin (M0 p)//left p j=v} ≃ oldRows p (.inl i):=
    (wire p).subtypeEquiv (fun _=>finSumFinEquiv.injective.eq_iff)
  exact (Fintype.card_congr (PermissionUniversalAugmentedDegree.variableSide p.F i)).trans_le
    ((Fintype.card_congr e).symm.trans_le (checked v))

theorem inherited {I E V W:Type} [Fintype I] [Fintype E] [DecidableEq V] [DecidableEq W] (f:I→V) (g:E→W)
    (wire:I↪E) (vtx:V→W) (end_:∀i,g (wire i)=vtx (f i)) (D:ℕ)
    (checked:∀w,Fintype.card {e:E//g e=w}≤D) (v:V):
    Fintype.card {i:I//f i=v}≤D:=by
  let e:{i:I//f i=v}↪{j:E//g j=vtx v}:=
    ⟨fun i=>⟨wire i.val,(end_ i.val).trans (congrArg vtx i.property)⟩,
    fun a b eq_=>Subtype.ext (wire.injective (congrArg Subtype.val eq_))⟩
  exact (Fintype.card_le_of_embedding e).trans (checked (vtx v))

theorem geometry (p:Formula) (pos:0<ar p)
    (checked:∀i,Fintype.card (Fiber p.F i)≤Packing.degree (2^lam p) 1):
    (∀i j,SourceFilling.adjust (originalLoad p i j)≤baseHeight p) ∧
    (∀i j,16*originalLoad p i j<Boundary.Literal.height_ p):=by
  have size:131072≤lam p:=by change 0<2*(lam p/131072) at pos;omega
  have lim:=fits_clock (lam p) size
  have three:3≤bound (lam p):=Nat.le_max_left _ _
  have old (i):Fintype.card (Fiber p.F i)≤bound (lam p):=(checked i).trans (Nat.le_max_right _ _)
  exact ⟨(layoutOf p _ three old lim).room,Boundary.Literal.scarcity p _ three
    (fun i=>(NormalBarrier.CircuitOrdinary.occurrences_card p.F i).symm.trans_le (old i)) lim⟩

theorem from_active (p:Formula) (t:NativeMesh.Points (ar p) (lam p/131072))
    {E W:Type} [Fintype E] [DecidableEq W] (x:E→W) (seat:Fin (M0 p)↪E) (vertex:Fin (s0 p)→W)
    (literal:∀i,x (seat i)=vertex (left p i))
    (checked:∀w,Fintype.card {e:E//x e=w}≤Packing.degree (2^lam p) 1):
    (∀i j,SourceFilling.adjust (originalLoad p i j)≤baseHeight p) ∧
    (∀i j,16*originalLoad p i j<Boundary.Literal.height_ p):=
  geometry p (positive p t) (occurrences_of_ports p _
    (inherited (left p) x seat vertex literal _ checked))

#print axioms fits_clock
#print axioms occurrences_of_ports
#print axioms inherited
#print axioms geometry
#print axioms from_active
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.Actual
