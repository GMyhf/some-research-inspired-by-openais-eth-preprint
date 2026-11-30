import Paper7.FinitePrecisionZeroMode
import Paper7.FinitePrecisionPersistedPorts

/-! An actual retained two-port subdivision contributes one Boolean
spin. The network-level zero-mode formula follows by changing
variables on the physical child columns, including empty groups. -/

namespace Paper7.SubdivisionSpin

open FinitePrecision NativeNetwork NativeTiles NativePackets SelectedRows ModeLabels ZeroMode PersistedPorts Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {R:Type} [CommRing R] {a B d r n:ℕ} {N:Net R}
  (F:Packing N a B) (O:Ownership F d r)

abbrev Owned (g:Fin r) := {w:N.W // O.cg w=g}

structure Binary (N:Net R) where
  ports : (w:N.W)→Bool ≃ {e:N.E // N.right e=w}
  equality : ∀w x,N.rval w x=if x (ports w false).val=x (ports w true).val then 1 else 0

variable (D:Binary N)

noncomputable def fiberPair (g:Fin r) : ColFiber F O g ≃ Owned F O g×Bool where
  toFun q:=(q.1,(D.ports q.1.val).symm q.2)
  invFun q:=⟨q.1,D.ports q.1.val q.2⟩
  left_inv q:=by rcases q with ⟨w,e⟩;simp
  right_inv q:=by rcases q with ⟨w,e⟩;simp

noncomputable def position (g:Fin r) : ChildCols F O g ≃ Owned F O g×Bool :=
  (Equiv.ofBijective _ (col_bijective F O g)).trans (fiberPair F O D g)

noncomputable def assign {g:Fin r} (x:Owned F O g×Bool→Bool) : ColBits O.tiles g :=
  fun p r j=>x (position F O D g ⟨p,r,j⟩)

noncomputable def assignEquiv (g:Fin r) : (Owned F O g×Bool→Bool) ≃ ColBits O.tiles g where
  toFun:=assign F O D
  invFun y:=fun c=>let q:=(position F O D g).symm c;y q.1 q.2.1 q.2.2
  left_inv x:=by funext c;exact congrArg x ((position F O D g).apply_symm_apply c)
  right_inv x:=by
    funext p r j
    exact congrArg (fun q:ChildCols F O g=>x q.1 q.2.1 q.2.2) ((position F O D g).symm_apply_apply ⟨p,r,j⟩)

theorem wire_position {g:Fin r} (q:ChildCols F O g) :
    (D.ports (position F O D g q).1.val (position F O D g q).2).val=
      F.colWire ⟨q.1,O.tiles.colAt q.1 ⟨g,q.2.1,q.2.2⟩⟩ := by
  let w:=colFiber F O g q
  exact congrArg Subtype.val ((D.ports w.1.val).apply_symm_apply w.2)

theorem assigned {g:Fin r} (x:Owned F O g×Bool→Bool) (w:Owned F O g) (b:Bool) :
    colEmbed F O g (assign F O D x) (D.ports w.val b).val=x (w,b) := by
  let c:=(position F O D g).symm (w,b)
  have own : position F O D g c=(w,b):=(position F O D g).apply_symm_apply _
  have wire:=wire_position F O D c
  rw [own] at wire
  rw [wire,col_physical]
  exact congrArg x own

theorem column_product {g:Fin r} (x:Owned F O g×Bool→Bool) :
    retainedCol F O g (assign F O D x)=∏w:Owned F O g,if x (w,false)=x (w,true) then 1 else 0 := by
  unfold retainedCol
  apply prod_congr rfl;intro w _;rw [D.equality,assigned,assigned]

def pairAssignment (W:Type) : ((W→Bool)×(W→Bool)) ≃ (W×Bool→Bool) where
  toFun x:=fun w=>if w.2 then x.2 w.1 else x.1 w.1
  invFun x:=(fun w=>x (w,false),fun w=>x (w,true))
  left_inv x:=by simp
  right_inv x:=by funext w;rcases w with ⟨w,b⟩;cases b <;> rfl

theorem collapse {W:Type} [Fintype W] [DecidableEq W] (f:(W×Bool→Bool)→R) :
    (∑x:W×Bool→Bool,f x*∏w:W,if x (w,false)=x (w,true) then 1 else 0)=
      ∑x:W→Bool,f (fun u=>x u.1) := by
  classical
  rw [←(pairAssignment W).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl;intro x _
  rw [sum_eq_single x]
  · have h:(pairAssignment W) (x,x)=fun u=>x u.1:=by funext u;simp [pairAssignment]
    simp [h]
  · intro y _ ne
    obtain ⟨w,hw⟩:∃w,y w≠x w:=Classical.not_forall.mp fun h=>ne (funext h)
    have fail:(∏v:W,if (pairAssignment W) (x,y) (v,false)=(pairAssignment W) (x,y) (v,true) then (1:R) else 0)=0 :=
      prod_eq_zero (mem_univ w) (by simp [pairAssignment,Ne.symm hw])
    rw [fail,mul_zero]
  · simp

set_option maxHeartbeats 1000000 in
theorem zero_spin (s:Symbols B r) (small:d<a) (t:Word (a+1)) (z:R) (lab:Printed O.tiles s)
    (matrix:Routing (weights F.P t z) t) (g:Fin r) :
    contraction (SelectedRecurrence.childNet s small t z F O (empty s d n) g)=
      ∑x:Owned F O g→Bool,retainedRow F O g (route O.tiles t g (assign F O D (fun u=>x u.1))) := by
  rw [actual_child s small t z F O matrix lab,←(assignEquiv F O D g).sum_comp]
  change (∑x:Owned F O g×Bool→Bool,retainedRow F O g (route O.tiles t g (assign F O D x))*retainedCol F O g (assign F O D x))=_
  simp_rw [column_product F O D]
  exact collapse (W:=Owned F O g) (fun x=>retainedRow F O g (route O.tiles t g (assign F O D x)))

#print axioms assigned
#print axioms zero_spin

end Paper7.SubdivisionSpin
