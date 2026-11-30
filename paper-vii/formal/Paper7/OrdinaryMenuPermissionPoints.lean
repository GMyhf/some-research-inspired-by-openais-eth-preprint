import Paper7.GlobalParityHamiltonianPermission
import Paper7.OrdinaryMenuThresholdDecision

/-! One and the same positive physical permission per directed edge is
repainted. The two public cases are the empty graph and the directed
successor cycle on the complete loopless topology. -/
noncomputable section
namespace Paper7.OrdinaryMenuPermission
open DefinitionalCNF OrdinaryPermissions PermanentEncoding HCSwitch GlobalParityHamiltonianPermission
  GlobalParityHamiltonianHard HCPermissions HamiltonianWitness Equiv
open scoped Classical
variable {n K:ℕ}
abbrev N (n:ℕ):=n+2
abbrev Full (n:ℕ):=loopless (N n)
def successor (n:ℕ) (i j:Fin (N n)):Bool:=decide (j=finRotate (N n) i)
abbrev hard (root:Fin (N n)) (rep:Edge (Full n)→Fin K) (G:Fin (N n)→Fin (N n)→Bool):=
  immutable (Full n) root (bits (fun _=>true) (fun e i=>if i=rep e then gate G e else true))
theorem cycle_one:Nat.card (Supported (successor n))=1:=by
  let c:Supported (successor n):=⟨finRotate (N n),RootedWalk.rotation_spans _,fun _=>decide_eq_true rfl⟩
  have only (v:Supported (successor n)):v=c:=by
    apply Subtype.ext;apply Equiv.ext;intro i
    exact of_decide_eq_true (v.property.2 i)
  exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun v u=>(only v).trans (only u).symm⟩,⟨c⟩⟩
theorem empty_zero:Nat.card (Supported (fun _ _:Fin (N n)=>false))=0:=by
  letI:IsEmpty (Supported (fun _ _:Fin (N n)=>false)):=⟨fun q=>Bool.false_ne_true (q.property.2 0)⟩
  simp
theorem represented (root:Fin (N n)) (rep:Edge (Full n)→Fin K)
    (G:Fin (N n)→Fin (N n)→Bool) (loop:∀i,G i i=false):Nat.card (model (hard root rep G))=Nat.card (Supported G):=by
  rw [Nat.card_eq_fintype_card,HCPermissions.full_cube,←Nat.card_eq_fintype_card]
  exact Nat.card_congr (filtered G loop)
theorem unique (root:Fin (N n)) (rep:Edge (Full n)→Fin K):
    Nat.card (model (hard root rep (successor n)))=1:=by
  apply (represented root rep _ ?_).trans cycle_one
  intro i;unfold successor;apply decide_eq_false;intro e
  have h:finRotate (n+2) i≠i:=by simp
  exact h e.symm
theorem empty (root:Fin (N n)) (rep:Edge (Full n)→Fin K):
    Nat.card (model (hard root rep (fun _ _=>false)))=0:=(represented root rep _ (fun _=>rfl)).trans empty_zero
theorem same (root:Fin (N n)) (rep:Edge (Full n)→Fin K) (G H:Fin (N n)→Fin (N n)→Bool):
    OrdinaryPermissions.incidences (hard root rep G)=OrdinaryPermissions.incidences (hard root rep H):=HCPermissions.invariant .. 
open OrdinaryMenuThreshold
theorem all_counts {w:ℕ} (B:Fin (2^w)) (root:Fin (N n)) (rep:Edge (Full n)→Fin K):
    Nat.card (Model (joined (formula (FiniteThreshold.digits w B.val)) (hard root rep (successor n))))=B.val:=by
  rw [combined,FiniteThreshold.number_digits _ _ B.isLt]
  change _*Nat.card (model _)=_;rw [unique,Nat.mul_one]
theorem whole_task {w:ℕ} (positive:0<w) (root:Fin (N n)) (rep:Edge (Full n)→Fin K)
    (G:Fin (N n)→Fin (N n)→Bool) (loop:∀i,G i i=false):
    Nat.card (Model (joined (formula (FiniteThreshold.digits w 1)) (hard root rep G)))=Nat.card (Supported G):=by
  rw [combined,FiniteThreshold.number_digits _ _ (one_lt_pow₀ (by decide:1<2) positive.ne'),one_mul]
  exact represented root rep G loop

end Paper7.OrdinaryMenuPermission
#print axioms Paper7.OrdinaryMenuPermission.unique
#print axioms Paper7.OrdinaryMenuPermission.all_counts
#print axioms Paper7.OrdinaryMenuPermission.whole_task
