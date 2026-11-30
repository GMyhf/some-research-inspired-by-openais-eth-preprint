import Paper7.NativeValueSpaceRelativeCount
import Paper7.NormalBarrierTracePhysicalWordSize

/-! Convert the actual padded binary population into its canonical
self-delimiting root value with no unary expansion of that population.
Only its significant bit length is materialized in unary. -/
noncomputable section
namespace Paper7.NativeValueOracle.SpaceCount
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf CircuitLanguages CircuitLanguages.Preparation Relativized
  ReductionLanguages CircuitEncoding.Code MainUniform Numbers
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 750000

theorem canonical {α:Type} (B n:α→ℕ) (wide:∀a,0<B a) (fits:∀a,n a<2^B a):
    Prints (fun a=>field (B a) (n a)) (fun a=>Fields.natField (n a)):=by
  let s:=fun a=>field (B a) (n a)
  have rev_:Prints s (fun a=>MaskFile.mask (B a) (n a)):=by
    apply (CircuitBlocks.Boundary.Deployment.reverse_file.reindex s).congr
    intro a;change (field (B a) (n a)).reverse=_
    rw [PermissionExposedParameterField.field_reverse _ _ (fits a),List.reverse_reverse];rfl
  have sz:=NormalBarrier.BinaryModulus.Physical.FieldSize.significant s B n fits rev_
  have logical (v:ℕ):Fields.width v=if v.size=0 then 1 else v.size:=by
    by_cases nz:v=0
    · subst v;simp [Fields.width]
    · have pos:0<v.size:=Nat.size_pos.mpr (Nat.pos_of_ne_zero nz)
      rw [if_neg (Nat.ne_of_gt pos),ProbeSlots.size_eq,field_width _ nz]
  have w:Prints s (fun a=>tally (Fields.width (n a))):=by
    apply (sz.ifEmpty (constant s (tally 1)) sz).congr
    intro a;rw [logical];simp only [tally,List.length_replicate];split <;>rfl
  have all_:N s B:=(copy s).length_.computes.congr (fun a=>congrArg tally (field_length ..))
  have small(a:α):Fields.width (n a)≤B a:=by rw [logical];split <;>first|exact wide a|exact Nat.size_le.mpr (fits a)
  have reduced:=CNFPad.shrink small (fun a=>Fields.width_pos (n a)) w.computes all_ (copy s)
  exact (w.append (constant s [false])).append reduced

theorem root:SpaceFile.Runs CNFRoot.fixedSource CNFRoot.fixedValue:=by
  let z:=CNFPad.Job.n
  let test:=CNFRoot.accepts
  have counted:=original CNFRoot.source z test CNFRoot.width_ (SpaceFile.ordinary CNFRoot.verifier)
  let n:=fun p:CNFPad.Job=>witnesses z test p
  let b:=fun p:CNFPad.Job=>p.n+1
  have room(p:CNFPad.Job):n p<2^b p:=by
    have lim:=small z test p (cycles z p)
    rw [all_draws] at lim;change n p≤2^p.n at lim
    change n p<2^(p.n+1);rw [pow_succ];have:=Nat.two_pow_pos p.n;omega
  have whole:=SpaceFile.then_ counted (SpaceFile.ordinary (canonical b n (fun _=>Nat.zero_lt_succ _) room))
  apply SpaceFile.reindex (SpaceFile.congr whole (v:=CNFRoot.output) ?_) Subtype.val
  intro p;apply congrArg Fields.natField;apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun y=>CNFRoot.accepted ⟨p,y⟩)

end Paper7.NativeValueOracle.SpaceCount
#print axioms Paper7.NativeValueOracle.SpaceCount.canonical
#print axioms Paper7.NativeValueOracle.SpaceCount.root
