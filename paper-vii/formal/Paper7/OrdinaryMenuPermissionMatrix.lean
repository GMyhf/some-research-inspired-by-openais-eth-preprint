import Paper7.OrdinaryMenuPermissionPhysicalPair
import Paper7.GlobalParityQueryInputs

/-! The actual padded signed word of an arbitrary nonempty loopless adjacency
matrix denotes its original directed Hamiltonian count. Only copy zero at
positive addresses depends on the edges. The reflected physical word and the
all-zero masking geometry continue to use the same literal source. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.PermissionRaw.Matrix
open DefinitionalCNF OrdinaryPermissions PermanentEncoding HCSwitch HCPermissions
open GlobalParityHamiltonianPermission GlobalParityHamiltonianHard GlobalParityPrintedPadding
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
attribute [local irreducible] Prints Computes GlobalParityCompleteHost.form GlobalParitySignedHost.raw

structure Graph where
  n : ℕ
  positive : 0<n
  cells : Fin (n*n)→Bool
  noLoop : ∀v,GlobalParityPaddedFile.graph cells v v=false

def input (p:Graph) := GlobalParitySquareSource.input p.n p.cells
def signs (p:Graph) := Fields.word (GlobalParityPaddedFile.file p.cells)
def adjacency (p:Graph) := GlobalParityPaddedFile.graph p.cells
def paddedEdge (p:Graph) := GlobalParityPaddingGraph.bit p.n (extra p.n) (GlobalParityPaddedCount.total (adjacency p))
def cycles (p:Graph) := Nat.card (Supported (adjacency p))

def permissions (G:ℕ→ℕ→Bool) (j:Job) : Prop :=
  (∀e,j.s (.inl e)=true) ∧ ∀e i,j.s (.inr (e,i))=
    if i.val=0 then G e.val.1.val e.val.2.val else true

theorem ordinary : Prints (Fields.bits∘input) (Fields.bits∘signs) := by
  obtain ⟨D,o,f,C,k,time,h⟩:=GlobalParityPaddedFile.ordinary
  unfold Prints
  refine ⟨D,o,f,C,k,time,fun p=>?_⟩
  simp only [Function.comp_apply,Fields.word_bits]
  exact h p.n p.positive p.cells

private theorem original_models (d K:ℕ) (neg:Edge (loopless (d+1))→Bool) (pos:Edge (loopless (d+1))→Fin K→Bool) :
    Nat.card (model (CubeFiles.formula d K (bits neg pos)).F)=Nat.card (model (immutable (loopless (d+1)) 0 (bits neg pos))) := by
  change Nat.card (model (GlobalParitySignedModels.whole d K neg pos))=_
  exact Nat.card_congr (GlobalParitySignedModels.models d K neg pos)

private theorem asJob (D K:ℕ) (r:Fin D) (rz:r.val=0) (positive:0<K)
    (G:ℕ→ℕ→Bool) (x:Input) (size_:x.1=D^2*(K+1)) (clock:K=PhysicalCells.printedK D)
    (live:∀i,GlobalParityBareSigns.ram x (GlobalParityPermissionOffsets.offset i)=
      bits (fun _:Edge (loopless D)=>true) (fun e i=>if i=(⟨0,positive⟩:Fin K) then G e.val.1.val e.val.2.val else true) i)
    (count_:ℕ) (evaluated:Nat.card (model (immutable (loopless D) r (bits (fun _=>true)
      (fun e i=>if i=(⟨0,positive⟩:Fin K) then G e.val.1.val e.val.2.val else true))))=count_) :
    ∃j:Job,j.x=x ∧ j.d+1=D ∧ permissions G j ∧ Nat.card (model (formula j).F)=count_ := by
  cases D with
  | zero=>exact Fin.elim0 r
  | succ d=>
    have rr:r=0:=Fin.ext rz
    subst r
    let a:=fun (e:Edge (loopless (d+1))) (i:Fin K)=>if i=(⟨0,positive⟩:Fin K) then G e.val.1.val e.val.2.val else true
    let j:Job:=⟨d,K,clock,x,size_,bits (fun _=>true) a,live⟩
    have value:Nat.card (model (formula j).F)=count_:=by
      change Nat.card (model (CubeFiles.formula d K (bits (fun _=>true) a)).F)=count_
      exact (original_models d K (fun _=>true) a).trans evaluated
    refine ⟨j,rfl,rfl,⟨fun _=>rfl,?_⟩,value⟩
    intro e i
    change (if i=(⟨0,positive⟩:Fin K) then _ else true)=(if i.val=0 then _ else true)
    by_cases h:i.val=0
    · rw [if_pos h,if_pos (Fin.ext h)]
    · rw [if_neg h,if_neg (fun eq_=>h (congrArg Fin.val eq_))]

theorem represented (p:Graph) : ∃j:Job,j.x=signs p ∧ j.d+1=GlobalParityPaddedCount.N p.n ∧
    permissions (paddedEdge p) j ∧ Nat.card (model (formula j).F)=cycles p := by
  let D:=GlobalParityPaddedCount.N p.n
  let K:=PhysicalCells.printedK D
  have dim:D=size p.n:=(parameters p.n).2.2.2
  have dpos:0<D:=p.positive.trans_le (Nat.le_add_right ..)
  have kpos:0<K:=PrintedWidths.positive_copies D
  have bytes:signs p=Fields.word (GlobalParityPermissionBits.word D K (paddedEdge p)):=by
    unfold signs GlobalParityPaddedFile.file
    rw [←dim,←GlobalParityPaddedCount.original_K]
    rfl
  have len:(signs p).1=D^2*(K+1):=by
    rw [bytes]
    change (GlobalParityPermissionBits.word D K (paddedEdge p)).length=_
    rw [GlobalParityQueryInputs.mass_ _ _ kpos,pow_two]
  apply asJob D K ⟨0,dpos⟩ rfl kpos (paddedEdge p) (signs p) len rfl
  · intro i
    rw [bytes]
    exact GlobalParityBareSigns.word_cell _ _ _ (GlobalParityPermissionOffsets.actual (paddedEdge p) kpos i)
  · exact GlobalParityPaddedCount.fixed (adjacency p) p.positive p.noLoop

def actual (p:Graph) : Job := Classical.choose (represented p)
theorem source (p:Graph) : (actual p).x=signs p := (Classical.choose_spec (represented p)).1
theorem order (p:Graph) : (actual p).d+1=GlobalParityPaddedCount.N p.n := (Classical.choose_spec (represented p)).2.1
theorem fixed_ports (p:Graph) : permissions (paddedEdge p) (actual p) := (Classical.choose_spec (represented p)).2.2.1
theorem exact_count (p:Graph) : Nat.card (model (formula (actual p)).F)=cycles p := (Classical.choose_spec (represented p)).2.2.2

theorem posted_digits (p:Graph) (k:ℕ) (live:Chronological.dimension (actual p).d=k+2) (i:Fin (k+2+1)) :
    (reflected (actual p) k live).val.testBit i.val=(cycles p).testBit i.val := by
  let j:=actual p
  let H:=pairGeometry j.d k live
  have exposed:=H.postedDigits (surface j) (same_incidence j k live) (Fintype.card (Fin (Chronological.shape j.d).n)+H.units) i
  exact exposed.trans (congrArg (fun n:ℕ=>n.testBit i.val) ((actual_count j).trans (exact_count p)))

#print axioms ordinary
#print axioms represented
#print axioms posted_digits
end Paper7.OrdinaryMenuDiagonal.PermissionRaw.Matrix
